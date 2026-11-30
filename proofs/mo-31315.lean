import OMAStatements.S_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hS
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      set T1 : Set ℝ := (fun p : OMA.S_mo_31315.Point => p.1) '' S with hT1
      set T2 : Set ℝ := (fun p : OMA.S_mo_31315.Point => p.2) '' S with hT2
      have hne1 : T1.Nonempty := ⟨x₀.1, x₀, hx₀, rfl⟩
      have hne2 : T2.Nonempty := ⟨x₀.2, x₀, hx₀, rfl⟩
      have key : ∀ x ∈ S, ∀ y ∈ S,
          x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1 ∧ x.2 ≤ y.2 + 1 ∧ y.2 ≤ x.2 + 1 := by
        intro x hx y hy
        have h := hS x hx y hy
        simp only [OMA.S_mo_31315.sqDist] at h
        have h1 : (x.1 - y.1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.2 - y.2)]
        have h2 : (x.2 - y.2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 - y.1)]
        have a1 : |x.1 - y.1| ≤ 1 := abs_le.mpr
          ⟨by nlinarith [sq_nonneg (x.1 - y.1 + 1)], by nlinarith [sq_nonneg (x.1 - y.1 - 1)]⟩
        have a2 : |x.2 - y.2| ≤ 1 := abs_le.mpr
          ⟨by nlinarith [sq_nonneg (x.2 - y.2 + 1)], by nlinarith [sq_nonneg (x.2 - y.2 - 1)]⟩
        rw [abs_le] at a1 a2
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have bdd1 : BddBelow T1 := by
        refine ⟨x₀.1 - 1, ?_⟩
        rintro t ⟨x, hx, rfl⟩
        have := (key x hx x₀ hx₀).2.1
        linarith
      have bdd2 : BddBelow T2 := by
        refine ⟨x₀.2 - 1, ?_⟩
        rintro t ⟨x, hx, rfl⟩
        have := (key x hx x₀ hx₀).2.2.2
        linarith
      refine ⟨sInf T1, sInf T2, fun x hx => ?_⟩
      have hx1 : x.1 ∈ T1 := ⟨x, hx, rfl⟩
      have hx2 : x.2 ∈ T2 := ⟨x, hx, rfl⟩
      have l1 : sInf T1 ≤ x.1 := csInf_le bdd1 hx1
      have u1 : x.1 ≤ sInf T1 + 1 := by
        have hle : x.1 - 1 ≤ sInf T1 := le_csInf hne1 (fun t ht => by
          obtain ⟨y, hy, rfl⟩ := ht
          have := (key x hx y hy).1
          linarith)
        linarith
      have l2 : sInf T2 ≤ x.2 := csInf_le bdd2 hx2
      have u2 : x.2 ≤ sInf T2 + 1 := by
        have hle : x.2 - 1 ≤ sInf T2 := le_csInf hne2 (fun t ht => by
          obtain ⟨y, hy, rfl⟩ := ht
          have := (key x hx y hy).2.2.1
          linarith)
        linarith
      show sInf T1 ≤ x.1 ∧ x.1 ≤ sInf T1 + 1 ∧ sInf T2 ≤ x.2 ∧ x.2 ≤ sInf T2 + 1
      exact ⟨l1, u1, l2, u2⟩
    · refine ⟨0, 0, fun x hx => ?_⟩
      exact absurd ⟨x, hx⟩ hne
  · intro a b x hx y hy
    simp only [OMA.S_mo_31315.box, Set.mem_ofPred_eq] at hx hy
    obtain ⟨h1, h2, h3, h4⟩ := hx
    obtain ⟨h5, h6, h7, h8⟩ := hy
    have a1 : |x.1 - y.1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have a2 : |x.2 - y.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [abs_le] at a1 a2
    have s1 : (x.1 - y.1) ^ 2 ≤ 1 := by nlinarith [a1.1, a1.2, sq_nonneg (x.1 - y.1)]
    have s2 : (x.2 - y.2) ^ 2 ≤ 1 := by nlinarith [a2.1, a2.2, sq_nonneg (x.2 - y.2)]
    simp only [OMA.S_mo_31315.sqDist]
    linarith
