import IOSim.Classes

/-! # Running for real: every operation is the one from `IO` or `Std` -/

instance : MonadConc IO where
  Ref := IO.Ref
  mkRef a := IO.mkRef a
  getRef r := r.get
  setRef r a := r.set a
  modifyGetRef r f := r.modifyGet f
  BaseMutex := Std.BaseMutex
  newBaseMutex := Std.BaseMutex.new
  lock x := x.lock
  tryLock x := x.tryLock
  unlock x := x.unlock
  Condvar := Std.Condvar
  newCondvar := Std.Condvar.new
  waitCondvar c x := c.wait x
  notifyOne c := c.notifyOne
  notifyAll c := c.notifyAll
  Task := Task
  functorTask := { map := fun f t => t.map f (sync := true) }
  pureTask := Task.pure
  asTask act prio := IO.asTask act prio
  mapTask f t prio := IO.mapTask f t prio
  bindTask t f prio := IO.bindTask t f prio
  wait t := IO.wait t
  waitAny ts h := IO.waitAny ts h
  cancel t := IO.cancel t
  checkCanceled := IO.checkCanceled
  hasFinished t := IO.hasFinished t
  Promise := IO.Promise
  newPromise := IO.Promise.new
  resolvePromise p a := p.resolve a
  promiseResult? p := p.result?
  promiseResult! p := p.result!
  sleep ms := IO.sleep ms
  monoNanosNow := IO.monoNanosNow
  rand lo hi := IO.rand lo hi
  println s := IO.println s

instance : MonadChannel IO where
  CloseableChannel := Std.CloseableChannel
  new cap := Std.CloseableChannel.new cap
  trySend c a := c.trySend a
  send c a := (c.send a : BaseIO _)
  close c := c.close
  isClosed c := c.isClosed
  tryRecv c := c.tryRecv
  recv c := (c.recv : BaseIO _)
