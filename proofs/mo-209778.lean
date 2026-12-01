import OMAStatements.S_mo_209778

open OMA.S_mo_209778

theorem bddAbove_eig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove {r : ℝ | ∃ μ : ℂ, IsEigenvalue M μ ∧ r = ‖μ‖} := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun r hr => ?_⟩
    obtain ⟨μ, ⟨x, hx0, hx⟩, rfl⟩ := hr
    exact absurd (Subsingleton.elim x 0) hx0
  · refine ⟨∑ i, ∑ j, ‖M i j‖, fun r hr => ?_⟩
    obtain ⟨μ, ⟨x, hx0, hx⟩, rfl⟩ := hr
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (s := Finset.univ) (fun i => ‖x i‖) hne
    have hpos : 0 < ‖x i0‖ := by
      by_contra h
      push_neg at h
      apply hx0
      funext i
      have h1 := hi0 i (Finset.mem_univ i)
      have h2 : ‖x i‖ ≤ 0 := le_trans h1 h
      rwa [norm_le_zero_iff] at h2
    have key : ‖μ‖ * ‖x i0‖ ≤ (∑ j, ‖M i0 j‖) * ‖x i0‖ := by
      calc ‖μ‖ * ‖x i0‖ = ‖μ • x i0‖ := (norm_smul μ (x i0)).symm
        _ = ‖(μ • x) i0‖ := by rw [Pi.smul_apply]
        _ = ‖(Matrix.mulVec M x) i0‖ := by rw [← hx]
        _ = ‖∑ j, M i0 j * x j‖ := by rw [Matrix.mulVec_apply]; rfl
        _ ≤ ∑ j, ‖M i0 j * x j‖ := norm_sum_le _ _
        _ = ∑ j, ‖M i0 j‖ * ‖x j‖ := by simp
        _ ≤ ∑ j, ‖M i0 j‖ * ‖x i0‖ :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ j)) (norm_nonneg _)
        _ = (∑ j, ‖M i0 j‖) * ‖x i0‖ := (Finset.sum_mul _ _ _).symm
    have hle : ‖μ‖ ≤ ∑ j, ‖M i0 j‖ := le_of_mul_le_mul_right key hpos
    calc ‖μ‖ ≤ ∑ j, ‖M i0 j‖ := hle
      _ ≤ ∑ i, ∑ j, ‖M i j‖ :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
            (Finset.mem_univ i0)

def cA (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ![![0, a], ![0, 0]]
def cu : Fin 2 → ℂ := ![0, 1]
def cv : Fin 2 → ℂ := ![1, 0]
def cM (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ![![0, a], ![1, 0]]

theorem OMA.solution : type_of% @OMA.S_mo_209778.main := by
  rintro ⟨F, hF⟩
  set a : ℝ := (F 0 1 1) ^ 2 + 1 with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hab : (F 0 1 1) ^ 2 < a := by rw [ha]; nlinarith
  have hsqrt : F 0 1 1 < Real.sqrt a := by
    have h1 : Real.sqrt ((F 0 1 1) ^ 2) < Real.sqrt a :=
      Real.sqrt_lt_sqrt (by positivity) hab
    rw [Real.sqrt_sq_eq_abs] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  have hspecA : specRad (cA a) = 0 := by
    have hset : {r : ℝ | ∃ μ : ℂ, IsEigenvalue (cA a) μ ∧ r = ‖μ‖} = {0} := by
      ext r
      constructor
      · rintro ⟨μ, ⟨x, hx0, hx⟩, rfl⟩
        have e1 : (Matrix.mulVec (cA a) x) 1 = 0 := by
          show ∑ j : Fin 2, cA a 1 j * x j = 0
          simp [Fin.sum_univ_two, cA]
        have e0 : (Matrix.mulVec (cA a) x) 0 = a * x 1 := by
          show ∑ j : Fin 2, cA a 0 j * x j = a * x 1
          simp [Fin.sum_univ_two, cA]
        have c1 := congrFun hx 1
        rw [e1, Pi.smul_apply, smul_eq_mul] at c1
        have c0 := congrFun hx 0
        rw [e0, Pi.smul_apply, smul_eq_mul] at c0
        have hμ : μ = 0 := by
          by_contra hμ
          have hx1 : x 1 = 0 := by
            rcases mul_eq_zero.mp c1.symm with h | h
            · exact absurd h hμ
            · exact h
          rw [hx1] at c0
          simp at c0
          rcases c0 with h | h
          · exact absurd h hμ
          · have hx0' : x 0 = 0 := h
            apply hx0
            funext i
            fin_cases i <;> simp [hx0', hx1]
        simp [hμ]
      · rintro rfl
        refine ⟨0, ⟨![1, 0], by intro h; have h1 := congrFun h 0; simp at h1, ?_⟩, by simp⟩
        funext i
        fin_cases i
        · show ∑ j : Fin 2, cA a 0 j * ![1, 0] j = (0 : ℂ) • ![1, 0] 0
          simp [Fin.sum_univ_two, cA]
        · show ∑ j : Fin 2, cA a 1 j * ![1, 0] j = (0 : ℂ) • ![1, 0] 1
          simp [Fin.sum_univ_two, cA]
    show sSup {r : ℝ | ∃ μ : ℂ, IsEigenvalue (cA a) μ ∧ r = ‖μ‖} = 0
    rw [hset, csSup_singleton]
  have hu1 : euclNorm cu = 1 := by simp [euclNorm, Fin.sum_univ_two, cu]
  have hv1 : euclNorm cv = 1 := by simp [euclNorm, Fin.sum_univ_two, cv]
  have hM : cA a + Matrix.vecMulVec cu cv = cM a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.add_apply, Matrix.vecMulVec_apply] <;> simp [cA, cu, cv, cM]
  set s := Real.sqrt a with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg a
  have hssq : s ^ 2 = a := Real.sq_sqrt ha0
  have heig : IsEigenvalue (cM a) (s : ℂ) := by
    refine ⟨![s, 1], by intro h; have h1 := congrFun h 1; simp at h1, ?_⟩
    funext i
    fin_cases i
    · show ∑ j : Fin 2, cM a 0 j * ![s, 1] j = (s : ℂ) • ![s, 1] 0
      have h2 : (s:ℂ) ^ 2 = (a:ℂ) := by exact_mod_cast hssq
      simp [Fin.sum_univ_two, cM, smul_eq_mul]
      rw [← pow_two, h2]
    · show ∑ j : Fin 2, cM a 1 j * ![s, 1] j = (s : ℂ) • ![s, 1] 1
      simp [Fin.sum_univ_two, cM, Pi.smul_apply, smul_eq_mul]
  have hnorm : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hmem : s ∈ {r : ℝ | ∃ μ : ℂ, IsEigenvalue (cA a + Matrix.vecMulVec cu cv) μ ∧ r = ‖μ‖} := by
    rw [hM]
    exact ⟨s, heig, hnorm.symm⟩
  have hle : s ≤ specRad (cA a + Matrix.vecMulVec cu cv) := by
    show s ≤ sSup _
    exact le_csSup (bddAbove_eig _) hmem
  have hF2 := hF 2 (cA a) cu cv
  rw [hspecA, hu1, hv1] at hF2
  linarith
