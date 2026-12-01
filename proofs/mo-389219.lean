import OMAStatements.S_mo_389219

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  intro n
  set G : ℂ × ℂ → ℂ × ℂ := fun p => (p.2, 5 * (p.2 ^ 2 - p.1 - 1)) with hG
  have FG : ∀ p : ℂ × ℂ, OMA.S_mo_389219.F (G p) = p := by
    intro ⟨z, w⟩
    simp only [hG, OMA.S_mo_389219.F]
    refine Prod.ext ?_ ?_
    · field_simp
      ring
    · rfl
  have GF : ∀ p : ℂ × ℂ, G (OMA.S_mo_389219.F p) = p := by
    intro ⟨z, w⟩
    simp only [hG, OMA.S_mo_389219.F]
    refine Prod.ext ?_ ?_
    · rfl
    · field_simp
      ring
  have h1 : Function.LeftInverse G^[n] OMA.S_mo_389219.F^[n] :=
    (Function.LeftInverse.iterate (fun p => GF p) n)
  have h2 : Function.RightInverse G^[n] OMA.S_mo_389219.F^[n] :=
    (Function.RightInverse.iterate (fun p => FG p) n)
  refine ⟨G^[n] (0, 0), h2 (0, 0), ?_⟩
  intro p hp
  have h := h1 p
  rw [hp] at h
  exact h.symm
