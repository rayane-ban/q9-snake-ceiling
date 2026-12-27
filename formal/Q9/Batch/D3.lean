module

public import Q9.Arith238

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Q9.A238
open Snake240

theorem b3_1_1 : batchOK238 3 [1,1] 1 1 = true := by decide +kernel

theorem b3_1_2 : batchOK238 3 [1,2] 1 2 = true := by decide +kernel

theorem b3_1_3 : batchOK238 3 [1,3] 1 3 = true := by decide +kernel

theorem b3_1_4 : batchOK238 3 [1,4] 1 4 = true := by decide +kernel

theorem b3_1_5 : batchOK238 3 [1,5] 1 5 = true := by decide +kernel

theorem b3_1_6 : batchOK238 3 [1,6] 1 6 = true := by decide +kernel

theorem b3_1_7 : batchOK238 3 [1,7] 1 7 = true := by decide +kernel

theorem b3_1_8 : batchOK238 3 [1,8] 1 8 = true := by decide +kernel

theorem b3_1_9 : batchOK238 3 [1,9] 1 9 = true := by decide +kernel

theorem b3_2 : batchOK238 3 [2] 2 2 = true := by decide +kernel

theorem b3_3 : batchOK238 3 [3] 2 3 = true := by decide +kernel

theorem b3_4 : batchOK238 3 [4] 2 4 = true := by decide +kernel

theorem b3_5 : batchOK238 3 [5] 2 5 = true := by decide +kernel

theorem b3_6 : batchOK238 3 [6] 2 6 = true := by decide +kernel

theorem b3_7 : batchOK238 3 [7] 2 7 = true := by decide +kernel

theorem b3_8 : batchOK238 3 [8] 2 8 = true := by decide +kernel

theorem b3_9 : batchOK238 3 [9] 2 9 = true := by decide +kernel

theorem b3_1 : batchOK238 3 [1] 2 1 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b3_1_1
  · exact b3_1_2
  · exact b3_1_3
  · exact b3_1_4
  · exact b3_1_5
  · exact b3_1_6
  · exact b3_1_7
  · exact b3_1_8
  · exact b3_1_9

theorem b3_root : batchOK238 3 [] 3 1 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b3_1
  · exact b3_2
  · exact b3_3
  · exact b3_4
  · exact b3_5
  · exact b3_6
  · exact b3_7
  · exact b3_8
  · exact b3_9

end Q9.A238
