module

public import Q9.Arith238

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Q9.A238
open Snake240

theorem b4_1_1_1 : batchOK238 4 [1,1,1] 1 1 = true := by decide +kernel

theorem b4_1_1_2 : batchOK238 4 [1,1,2] 1 2 = true := by decide +kernel

theorem b4_1_1_3 : batchOK238 4 [1,1,3] 1 3 = true := by decide +kernel

theorem b4_1_1_4 : batchOK238 4 [1,1,4] 1 4 = true := by decide +kernel

theorem b4_1_1_5 : batchOK238 4 [1,1,5] 1 5 = true := by decide +kernel

theorem b4_1_1_6 : batchOK238 4 [1,1,6] 1 6 = true := by decide +kernel

theorem b4_1_1_7 : batchOK238 4 [1,1,7] 1 7 = true := by decide +kernel

theorem b4_1_1_8 : batchOK238 4 [1,1,8] 1 8 = true := by decide +kernel

theorem b4_1_1_9 : batchOK238 4 [1,1,9] 1 9 = true := by decide +kernel

theorem b4_1_2 : batchOK238 4 [1,2] 2 2 = true := by decide +kernel

theorem b4_1_3 : batchOK238 4 [1,3] 2 3 = true := by decide +kernel

theorem b4_1_4 : batchOK238 4 [1,4] 2 4 = true := by decide +kernel

theorem b4_1_5 : batchOK238 4 [1,5] 2 5 = true := by decide +kernel

theorem b4_1_6 : batchOK238 4 [1,6] 2 6 = true := by decide +kernel

theorem b4_1_7 : batchOK238 4 [1,7] 2 7 = true := by decide +kernel

theorem b4_1_8 : batchOK238 4 [1,8] 2 8 = true := by decide +kernel

theorem b4_1_9 : batchOK238 4 [1,9] 2 9 = true := by decide +kernel

theorem b4_2_2 : batchOK238 4 [2,2] 2 2 = true := by decide +kernel

theorem b4_2_3 : batchOK238 4 [2,3] 2 3 = true := by decide +kernel

theorem b4_2_4 : batchOK238 4 [2,4] 2 4 = true := by decide +kernel

theorem b4_2_5 : batchOK238 4 [2,5] 2 5 = true := by decide +kernel

theorem b4_2_6 : batchOK238 4 [2,6] 2 6 = true := by decide +kernel

theorem b4_2_7 : batchOK238 4 [2,7] 2 7 = true := by decide +kernel

theorem b4_2_8 : batchOK238 4 [2,8] 2 8 = true := by decide +kernel

theorem b4_2_9 : batchOK238 4 [2,9] 2 9 = true := by decide +kernel

theorem b4_3_3 : batchOK238 4 [3,3] 2 3 = true := by decide +kernel

theorem b4_3_4 : batchOK238 4 [3,4] 2 4 = true := by decide +kernel

theorem b4_3_5 : batchOK238 4 [3,5] 2 5 = true := by decide +kernel

theorem b4_3_6 : batchOK238 4 [3,6] 2 6 = true := by decide +kernel

theorem b4_3_7 : batchOK238 4 [3,7] 2 7 = true := by decide +kernel

theorem b4_3_8 : batchOK238 4 [3,8] 2 8 = true := by decide +kernel

theorem b4_3_9 : batchOK238 4 [3,9] 2 9 = true := by decide +kernel

theorem b4_4_4 : batchOK238 4 [4,4] 2 4 = true := by decide +kernel

theorem b4_4_5 : batchOK238 4 [4,5] 2 5 = true := by decide +kernel

theorem b4_4_6 : batchOK238 4 [4,6] 2 6 = true := by decide +kernel

theorem b4_4_7 : batchOK238 4 [4,7] 2 7 = true := by decide +kernel

theorem b4_4_8 : batchOK238 4 [4,8] 2 8 = true := by decide +kernel

theorem b4_4_9 : batchOK238 4 [4,9] 2 9 = true := by decide +kernel

theorem b4_5 : batchOK238 4 [5] 3 5 = true := by decide +kernel

theorem b4_6 : batchOK238 4 [6] 3 6 = true := by decide +kernel

theorem b4_7 : batchOK238 4 [7] 3 7 = true := by decide +kernel

theorem b4_8 : batchOK238 4 [8] 3 8 = true := by decide +kernel

theorem b4_9 : batchOK238 4 [9] 3 9 = true := by decide +kernel

theorem b4_1_1 : batchOK238 4 [1,1] 2 1 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b4_1_1_1
  · exact b4_1_1_2
  · exact b4_1_1_3
  · exact b4_1_1_4
  · exact b4_1_1_5
  · exact b4_1_1_6
  · exact b4_1_1_7
  · exact b4_1_1_8
  · exact b4_1_1_9

theorem b4_1 : batchOK238 4 [1] 3 1 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b4_1_1
  · exact b4_1_2
  · exact b4_1_3
  · exact b4_1_4
  · exact b4_1_5
  · exact b4_1_6
  · exact b4_1_7
  · exact b4_1_8
  · exact b4_1_9

theorem b4_2 : batchOK238 4 [2] 3 2 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b4_2_2
  · exact b4_2_3
  · exact b4_2_4
  · exact b4_2_5
  · exact b4_2_6
  · exact b4_2_7
  · exact b4_2_8
  · exact b4_2_9

theorem b4_3 : batchOK238 4 [3] 3 3 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b4_3_3
  · exact b4_3_4
  · exact b4_3_5
  · exact b4_3_6
  · exact b4_3_7
  · exact b4_3_8
  · exact b4_3_9

theorem b4_4 : batchOK238 4 [4] 3 4 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact b4_4_4
  · exact b4_4_5
  · exact b4_4_6
  · exact b4_4_7
  · exact b4_4_8
  · exact b4_4_9

theorem b4_root : batchOK238 4 [] 4 1 = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b4_1
  · exact b4_2
  · exact b4_3
  · exact b4_4
  · exact b4_5
  · exact b4_6
  · exact b4_7
  · exact b4_8
  · exact b4_9

end Q9.A238
