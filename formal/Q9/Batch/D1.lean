module

public import Q9.Arith238

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Q9.A238
open Snake240

theorem b1_root : batchOK238 1 [] 1 1 = true := by decide +kernel

end Q9.A238
