module

public import Q9.Arith238

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Q9.A238
open Snake240

theorem b2_1 : batchOK238 2 [1] 1 1 = true := by decide +kernel

theorem b2_2 : batchOK238 2 [2] 1 2 = true := by decide +kernel

theorem b2_3 : batchOK238 2 [3] 1 3 = true := by decide +kernel

theorem b2_4 : batchOK238 2 [4] 1 4 = true := by decide +kernel

theorem b2_5 : batchOK238 2 [5] 1 5 = true := by decide +kernel

theorem b2_6 : batchOK238 2 [6] 1 6 = true := by decide +kernel

theorem b2_7 : batchOK238 2 [7] 1 7 = true := by decide +kernel

theorem b2_8 : batchOK238 2 [8] 1 8 = true := by decide +kernel

theorem b2_9 : batchOK238 2 [9] 1 9 = true := by decide +kernel

theorem b2_root : batchOK238 2 [] 2 1 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b2_1
  · exact b2_2
  · exact b2_3
  · exact b2_4
  · exact b2_5
  · exact b2_6
  · exact b2_7
  · exact b2_8
  · exact b2_9

end Q9.A238
