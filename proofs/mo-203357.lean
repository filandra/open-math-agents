import OMAStatements.S_mo_203357



theorem OMA.solution : type_of% @OMA.S_mo_203357.main := by
  intro K _ _ n
  have hcast : ∀ (d : ℕ) (hd : d ≤ 20) (i : Fin d), ((Fin.castLE hd i : Fin 20) : ℕ) = (i : ℕ) :=
    fun _ _ _ => rfl
  constructor
  · rintro ⟨H, hH⟩
    have h0 : ∀ j : Fin n, H 0 j ≠ 0 := by
      intro j
      have hd : (1 : ℕ) ≤ 20 := by norm_num
      have h1 := hH 1 hd ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
      rw [Matrix.det_fin_one] at h1
      have e : (Fin.castLE hd 0 : Fin 20) = 0 := by ext; simp
      simp only [Matrix.submatrix_apply, e] at h1
      exact h1
    have rinj : Function.Injective (fun j : Fin n => H 1 j / H 0 j) := by
      intro j0 j1 h
      by_contra hne
      have hd : (2 : ℕ) ≤ 20 := by norm_num
      let f : Fin 2 → Fin n := ![j0, j1]
      have hf : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact absurd hab hne
        · exact absurd hab.symm hne
      have h2 := hH 2 hd ⟨f, hf⟩
      rw [Matrix.det_fin_two] at h2
      have e0 : (Fin.castLE hd 0 : Fin 20) = 0 := by ext; simp [hcast]
      have e1 : (Fin.castLE hd 1 : Fin 20) = 1 := by ext; simp [hcast]
      simp only [Matrix.submatrix_apply, e0, e1, Function.Embedding.coeFn_mk, f,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at h2
      -- h2 : H 0 j0 * H 1 j1 - H 0 j1 * H 1 j0 ≠ 0
      have hdiv : H 1 j0 * H 0 j1 = H 1 j1 * H 0 j0 :=
        (div_eq_div_iff (h0 j0) (h0 j1)).mp h
      apply h2
      linear_combination -hdiv
    have hle := Fintype.card_le_of_injective _ rinj
    rwa [Fintype.card_fin] at hle
  · intro h
    let x : Fin n → K := (Fintype.equivFin K).symm ∘ (Fin.castLEEmb h)
    have hx : Function.Injective x :=
      (Fintype.equivFin K).symm.injective.comp (Function.Embedding.injective _)
    let H : Matrix (Fin 20) (Fin n) K := Matrix.of fun i j => x j ^ (i : ℕ)
    refine ⟨H, ?_⟩
    intro d hd c
    have hEq : H.submatrix (Fin.castLE hd) c =
        (Matrix.vandermonde (fun j => x (c j))).transpose := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Matrix.of_apply, Function.comp_apply]
      congr 1
    rw [hEq, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hx.comp (Function.Embedding.injective c)
