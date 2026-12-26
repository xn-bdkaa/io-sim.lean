import Std.Sync.Channel
import IOSim.Select

/-!
# Channels, abstracted over the monad

A class of its own because the `IO` instance is `Std.CloseableChannel` itself.
-/

class MonadChannel (m : Type → Type) [MonadConc m] where
  CloseableChannel : Type → Type
  new : (capacity : Option Nat) → m (CloseableChannel α)
  trySend : CloseableChannel α → α → m Bool
  send : CloseableChannel α → α →
    m (MonadConc.Task m (Except Std.CloseableChannel.Error Unit))
  close : CloseableChannel α → m Unit
  isClosed : CloseableChannel α → m Bool
  tryRecv : CloseableChannel α → m (Option α)
  recv : CloseableChannel α → m (MonadConc.Task m (Option α))
  recvSelector : CloseableChannel α → Conc.Selector m (Option α)

namespace Conc

/-- A FIFO channel: unbounded, a rendezvous (capacity 0), or buffered. -/
abbrev CloseableChannel (m : Type → Type) [MonadConc m] [MonadChannel m] (α : Type) : Type :=
  MonadChannel.CloseableChannel m α

variable {m : Type → Type} [MonadConc m] [MonadChannel m]

namespace CloseableChannel

def new (capacity : Option Nat := none) : m (CloseableChannel m α) := MonadChannel.new capacity
def trySend (c : CloseableChannel m α) (a : α) : m Bool := MonadChannel.trySend c a
/-- The task finishes once the value has been handed over, or the channel is closed. -/
def send (c : CloseableChannel m α) (a : α) :
    m (Conc.Task m (Except Std.CloseableChannel.Error Unit)) := MonadChannel.send c a
/-- Throws if the channel is already closed. -/
def close (c : CloseableChannel m α) : m Unit := MonadChannel.close c
def isClosed (c : CloseableChannel m α) : m Bool := MonadChannel.isClosed c
def tryRecv (c : CloseableChannel m α) : m (Option α) := MonadChannel.tryRecv c
/-- The task finishes with `none` once the channel is closed and drained. -/
def recv (c : CloseableChannel m α) : m (Conc.Task m (Option α)) := MonadChannel.recv c
def recvSelector (c : CloseableChannel m α) : Selector m (Option α) := MonadChannel.recvSelector c

/-- A view of a channel whose operations wait. -/
structure Sync (m : Type → Type) [MonadConc m] [MonadChannel m] (α : Type) where
  channel : CloseableChannel m α

def sync (c : CloseableChannel m α) : Sync m α := ⟨c⟩

/-- Throws if the channel is closed. -/
def Sync.send (c : Sync m α) (a : α) : m Unit := do
  if let .error e ← wait (← c.channel.send a) then throw (.userError (toString e))
def Sync.recv (c : Sync m α) : m (Option α) := do wait (← c.channel.recv)

/-- All values until the channel is closed. -/
instance : ForIn m (Sync m α) α where
  forIn c init f := do
    let mut b := init
    while true do
      let some a ← c.recv | break
      match ← f a b with
      | .yield b' => b := b'
      | .done b' => b := b'; break
    return b

end CloseableChannel

/-- A channel that cannot be closed. -/
structure Channel (m : Type → Type) [MonadConc m] [MonadChannel m] (α : Type) where
  private mk ::
  private inner : CloseableChannel m α

namespace Channel

def new (capacity : Option Nat := none) : m (Channel m α) := return ⟨← CloseableChannel.new capacity⟩
def trySend (c : Channel m α) (a : α) : m Bool := c.inner.trySend a
def send (c : Channel m α) (a : α) : m (Conc.Task m Unit) :=
  return (fun _ => ()) <$> (← c.inner.send a)
def tryRecv (c : Channel m α) : m (Option α) := c.inner.tryRecv
def recv [Inhabited α] (c : Channel m α) : m (Conc.Task m α) :=
  return (·.get!) <$> (← c.inner.recv)
def recvSelector [Inhabited α] (c : Channel m α) : Selector m α :=
  let s := c.inner.recvSelector
  { tryFn := return (← s.tryFn).map (·.get!)
    registerFn := fun w => do
      let p : Promise m (Except IO.Error (Option α)) ← Promise.new
      s.registerFn (w.withPromise p)
      chainTask p.result! fun r => w.promise.resolve (r.map (·.get!))
    unregisterFn := s.unregisterFn }

/-- A view of a channel whose operations wait. -/
structure Sync (m : Type → Type) [MonadConc m] [MonadChannel m] (α : Type) where
  channel : Channel m α

def sync (c : Channel m α) : Sync m α := ⟨c⟩
def Sync.send (c : Sync m α) (a : α) : m Unit := do wait (← c.channel.send a)
def Sync.recv [Inhabited α] (c : Sync m α) : m α := do wait (← c.channel.recv)

end Channel
end Conc
