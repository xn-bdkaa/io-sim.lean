import IOSim.Core
import IOSim.Sync

open Conc in
instance : MonadChannel (IOSim σ) where
  CloseableChannel := ChannelImpl.Channel (IOSim σ)
  new := ChannelImpl.new
  trySend := ChannelImpl.trySend
  send := ChannelImpl.send
  close := ChannelImpl.close
  isClosed := ChannelImpl.isClosed
  tryRecv := ChannelImpl.tryRecv
  recv := ChannelImpl.recv
