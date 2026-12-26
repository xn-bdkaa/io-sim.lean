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

end IOSim.Internal
