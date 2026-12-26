/-!
# The heap of a simulation

Internal, see `IOSim.Core`.
-/

namespace IOSim.Internal

private opaque AnyPointed : NonemptyType.{0}
/-- A value whose type has been forgotten. -/
def Any : Type := AnyPointed.type
instance : Nonempty Any := AnyPointed.property

private unsafe def Any.mkImpl {α : Type} (a : α) : Any := unsafeCast a
@[implemented_by Any.mkImpl] opaque Any.mk {α : Type} (a : α) : Any
private unsafe def Any.getImpl (α : Type) (x : Any) : Option α := some (unsafeCast x)
/-- Undefined behaviour unless `x` was made from an `α`. -/
@[implemented_by Any.getImpl] opaque Any.get (α : Type) (x : Any) : Option α

inductive Cell where
  /-- Accesses to a `quiet` reference are not scheduling points. -/
  | ref (value : Any) (quiet : Bool)
  | mutex (owner : Option Nat)
  /-- The threads that are waiting, oldest first. -/
  | condvar (waiters : List Nat)
  /-- A lock for one writer or several readers. -/
  | shared (writer : Option Nat) (readers : List Nat)
  /-- The owner and how often it holds the lock. -/
  | recursive (owner : Option (Nat × Nat))
  /-- The result of a thread or a promise. -/
  | task (value : Option Any) (canceled : Bool)

abbrev Heap := Array Cell

/-! ## What a step has to do with others -/

/-- Something that threads share. -/
inductive Resource where
  | cell (i : Nat)
  | tcp (i : Nat)
  | udp (i : Nat)
  /-- The order in which messages to this address arrive. -/
  | address (a : String)
  /-- All sockets. -/
  | sockets
  | ports
  /-- Links between hosts and random numbers of the network. -/
  | links
  | disk (host : Nat)
  /-- Everything there is besides cells and the resources below. -/
  | world
  /-- What is printed, and whether the simulation has ended. -/
  | console
  | random
  /-- The queue for workers. -/
  | workers
  | everything
  deriving BEq, Repr

structure Access where
  resource : Resource
  write : Bool
  deriving BEq, Repr

def Resource.overlaps : Resource → Resource → Bool
  | .everything, _ | _, .everything => true
  | .world, r | r, .world => match r with
    | .cell _ | .console | .random | .workers => false
    | _ => true
  | .sockets, .tcp _ | .sockets, .udp _ | .tcp _, .sockets | .udp _, .sockets => true
  | a, b => a == b

/-- Whether the order of two steps matters. If neither writes what the other one uses, executing them
in either order gives the same, up to the numbers of new cells and threads. -/
def conflict (a b : List Access) : Bool :=
  a.any fun x => b.any fun y => (x.write || y.write) && x.resource.overlaps y.resource

end IOSim.Internal
