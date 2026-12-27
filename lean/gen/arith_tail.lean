def checks238 (r : Nat) (K : List Nat) : List Int :=
  [0,1].flatMap fun e =>
    (List.range (9-r+ (if r == 9 then 1 else 0))).filterMap fun qn =>
      let q := Int.ofNat qn
      let R := Int.ofNat r
      let tt := 2*(9-R)-e-R*(10-R)+ks K-2*q
      let t := tt/2
      if tt % 2 == 0 && localOK r K e q t then some (gap238 r K e q t) else none

def batchOK238 (r : Nat) (pre : List Nat) (remaining low : Nat) : Bool :=
  (multisets remaining low).all (fun K =>
    (checks238 r (pre ++ K)).all (fun g => decide (0 ≤ g)))

theorem batchStep238 (r : Nat) (pre : List Nat) (remaining low : Nat)
    (h : ∀ i ∈ List.range (10-low),
      batchOK238 r (pre ++ [low+i]) remaining (low+i) = true) :
    batchOK238 r pre (remaining+1) low = true := by
  unfold batchOK238
  apply List.all_eq_true.mpr
  intro K hK
  rw [multisets] at hK
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hK
  obtain ⟨ks, hks, hEq⟩ := List.mem_map.mp hm
  subst K
  have hb := h i hi
  unfold batchOK238 at hb
  have hval := List.all_eq_true.mp hb ks hks
  simpa only [List.append_assoc, List.singleton_append] using hval

theorem gap238_mem_checks (r : Nat) (K : List Nat) (e t : Int) (qn : Nat)
    (he : e = 0 ∨ e = 1)
    (hq : qn < 9-r+(if r == 9 then 1 else 0))
    (hOK : localOK r K e (Int.ofNat qn) t = true)
    (ht : 2*t = 2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn) :
    gap238 r K e (Int.ofNat qn) t ∈ checks238 r K := by
  unfold checks238
  apply List.mem_flatMap.mpr
  refine ⟨e, ?_, ?_⟩
  · rcases he with rfl | rfl <;> simp
  · apply List.mem_filterMap.mpr
    refine ⟨qn, List.mem_range.mpr hq, ?_⟩
    have hdiv : (2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)/2 = t := by omega
    have hmod : (2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)%2 = 0 := by omega
    change (if ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)%2 == 0) &&
        localOK r K e (Int.ofNat qn)
          ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
            +ks K-2*Int.ofNat qn)/2)
      then some (gap238 r K e (Int.ofNat qn)
          ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
            +ks K-2*Int.ofNat qn)/2)) else none) =
        some (gap238 r K e (Int.ofNat qn) t)
    rw [hdiv, hmod, hOK]
    rfl

theorem gap238_of_root_batch (r : Nat) (K : List Nat) (e t : Int) (qn : Nat)
    (hb : batchOK238 r [] r 1 = true)
    (hlen : K.length = r) (hs : SortedFrom 1 K)
    (he : e = 0 ∨ e = 1)
    (hq : qn < 9-r+(if r == 9 then 1 else 0))
    (hOK : localOK r K e (Int.ofNat qn) t = true)
    (ht : 2*t = 2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn) :
    0 ≤ gap238 r K e (Int.ofNat qn) t := by
  have hk := multisets_complete 1 K hs
  rw [hlen] at hk
  unfold batchOK238 at hb
  have ha := List.all_eq_true.mp hb K hk
  simp only [List.nil_append] at ha
  exact of_decide_eq_true (List.all_eq_true.mp ha _
    (gap238_mem_checks r K e t qn he hq hOK ht))

theorem edgeW_antisymmetric (r k : Nat) : edgeW r k + edgeW k r = 0 := by
  have hm : min k r = min r k := Nat.min_comm k r
  have hx : max k r = max r k := Nat.max_comm k r
  by_cases h : r < k
  · have hn : ¬ k < r := by omega
    simp only [edgeW, ite_eq_left h, ite_eq_right hn]
    rw [hm, hx]
    omega
  · by_cases h' : k < r
    · simp only [edgeW, ite_eq_right h, ite_eq_left h']
      rw [hm, hx]
      omega
    · simp [edgeW, h, h']

end Q9.A238
