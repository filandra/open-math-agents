import OMAStatements.S_mo_31315

open OMA.S_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  have key : ∀ (S : Set Point), (∀ x ∈ S, ∀ y ∈ S, sqDist x y ≤ 1) →
      ∀ x ∈ S, ∀ y ∈ S, -1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ 1 ∧ -1 ≤ x.2 - y.2 ∧ x.2 - y.2 ≤ 1 := by
    intro S hS x hx y hy
    have h := hS x hx y hy
    simp only [sqDist] at h
    have h1 : 0 ≤ (x.1 - y.1) ^ 2 := by positivity
    have h2 : 0 ≤ (x.2 - y.2) ^ 2 := by positivity
    have e1 : (x.1 - y.1) ^ 2 ≤ 1 := by linarith
    have e2 : (x.2 - y.2) ^ 2 ≤ 1 := by linarith
    rw [sq_le_one_iff_abs_le_one] at e1 e2
    obtain ⟨h1a, h1b⟩ := abs_le.mp e1
    obtain ⟨h2a, h2b⟩ := abs_le.mp e2
    exact ⟨h1a, h1b, h2a, h2b⟩
  refine ⟨?_, ?_⟩
  · intro S hS
    by_cases hne : S.Nonempty
    · obtain ⟨s, hs⟩ := hne
      have kb := key S hS
      set A := Prod.fst '' S with hA
      set B := Prod.snd '' S with hB
      have hneA : A.Nonempty := ⟨s.1, ⟨s, hs, rfl⟩⟩
      have hneB : B.Nonempty := ⟨s.2, ⟨s, hs, rfl⟩⟩
      have bddA : BddBelow A := by
        refine ⟨s.1 - 1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have h1 := (kb z hz s hs).1
        linarith
      have bddB : BddBelow B := by
        refine ⟨s.2 - 1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have h1 := (kb z hz s hs).2.2.1
        linarith
      refine ⟨sInf A, sInf B, ?_⟩
      intro x hx
      have hx1lb : ∀ w ∈ A, x.1 - 1 ≤ w := by
        rintro _ ⟨z, hz, rfl⟩
        have h1 := (kb x hx z hz).2.1
        linarith
      have hx2lb : ∀ w ∈ B, x.2 - 1 ≤ w := by
        rintro _ ⟨z, hz, rfl⟩
        have h1 := (kb x hx z hz).2.2.2
        linarith
      have e1 : sInf A ≤ x.1 := csInf_le bddA ⟨x, hx, rfl⟩
      have e2 : x.1 ≤ sInf A + 1 := by
        have h := le_csInf hneA hx1lb
        linarith
      have e3 : sInf B ≤ x.2 := csInf_le bddB ⟨x, hx, rfl⟩
      have e4 : x.2 ≤ sInf B + 1 := by
        have h := le_csInf hneB hx2lb
        linarith
      exact ⟨e1, e2, e3, e4⟩
    · exact ⟨0, 0, by intro x hx; exact absurd ⟨x, hx⟩ hne⟩
  · intro a b x hx y hy
    simp only [box, Set.mem_setOf_eq] at hx hy
    have h1 : -1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ 1 := by
      constructor <;> linarith [hx.1, hx.2.1, hy.1, hy.2.1]
    have h2 : -1 ≤ x.2 - y.2 ∧ x.2 - y.2 ≤ 1 := by
      constructor <;> linarith [hx.2.2.1, hx.2.2.2, hy.2.2.1, hy.2.2.2]
    have e1 : (x.1 - y.1) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact abs_le.mpr h1
    have e2 : (x.2 - y.2) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact abs_le.mpr h2
    simp only [sqDist]
    linarith
