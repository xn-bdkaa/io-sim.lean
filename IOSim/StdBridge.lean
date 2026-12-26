module

public import Std.Async.Select
import all Std.Async.Select

/-! `Std.Async.Waiter.mk` is private, but needed to use the selectors of `Std` from outside. -/

/-- A waiter made of its parts. -/
public def Std.Async.Waiter.ofParts (finished : IO.Ref Bool)
    (promise : IO.Promise (Except IO.Error α)) : Std.Async.Waiter α :=
  Std.Async.Waiter.mk finished promise
