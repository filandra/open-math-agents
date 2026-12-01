import OMAStatements.S_mo_509120

open Matrix BigOperators

/-- Uniqueness of the Moore–Penrose inverse (over ℝ, transpose = adjoint). -/
lemma penrose_unique {n : ℕ} (M N₁ N₂ : Matrix (Fin n) (Fin n) ℝ)
    (h1 : M * N₁ * M = M) (h2 : N₁ * M * N₁ = N₁)
    (h3 : (M * N₁).transpose = M * N₁) (h4 : (N₁ * M).transpose = N₁ * M)
    (g1 : M * N₂ * M = M) (g2 : N₂ * M * N₂ = N₂)
    (g3 : (M * N₂).transpose = M * N₂) (g4 : (N₂ * M).transpose = N₂ * M) :
    N₁ = N₂ := by
  have g1r : M * (N₂ * M) = M := by rw [← mul_assoc]; exact g1
  have h1r : M * (N₁ * M) = M := by rw [← mul_assoc]; exact h1
  have key1 : (N₁ * M) * (N₂ * M) = N₁ * M := by simp only [mul_assoc, g1r]
  have key2 : (N₂ * M) * (N₁ * M) = N₂ * M := by simp only [mul_assoc, h1r]
  have e1t : (N₂ * M) * (N₁ * M) = N₁ * M := by
    have h := congrArg Matrix.transpose key1
    rw [Matrix.transpose_mul, g4, h4] at h
    exact h
  have e2t : (N₁ * M) * (N₂ * M) = N₂ * M := by
    have h := congrArg Matrix.transpose key2
    rw [Matrix.transpose_mul, h4, g4] at h
    exact h
  have hNM : N₁ * M = N₂ * M := (e2t.symm.trans key1).symm
  have key3 : (M * N₂) * (M * N₁) = M * N₁ := by simp only [← mul_assoc, g1]
  have key4 : (M * N₁) * (M * N₂) = M * N₂ := by simp only [← mul_assoc, h1]
  have f1t : (M * N₁) * (M * N₂) = M * N₁ := by
    have h := congrArg Matrix.transpose key3
    rw [Matrix.transpose_mul, h3, g3] at h
    exact h
  have f2t : (M * N₂) * (M * N₁) = M * N₂ := by
    have h := congrArg Matrix.transpose key4
    rw [Matrix.transpose_mul, g3, h3] at h
    exact h
  have hMN : M * N₁ = M * N₂ := (f2t.symm.trans key3).symm
  calc N₁ = N₁ * M * N₁ := h2.symm
    _ = (N₂ * M) * N₁ := by rw [hNM]
    _ = N₂ * (M * N₁) := by rw [mul_assoc]
    _ = N₂ * (M * N₂) := by rw [hMN]
    _ = N₂ := by rw [← mul_assoc]; exact g2

def Mz : Matrix (Fin 5) (Fin 5) ℤ := !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 1, 0, 0; 0, 1, 1, 0, 0]

def Nz : Matrix (Fin 5) (Fin 5) ℤ := !![0, 0, 0, 2, -1; 0, 0, 0, -1, 2; 0, 0, 0, 1, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

lemma z1 : Mz * Nz * Mz = 3 • Mz := by decide
lemma z2 : Nz * Mz * Nz = 3 • Nz := by decide
lemma z3 : (Mz * Nz).transpose = Mz * Nz := by decide
lemma z4 : (Nz * Mz).transpose = Nz * Mz := by decide
lemma zsum : ∑ i, ∑ j, Nz i j = 4 := by decide

lemma mapsmul (c : ℤ) (A : Matrix (Fin 5) (Fin 5) ℤ) :
    (c • A).map (algebraMap ℤ ℝ) = (c : ℝ) • A.map (algebraMap ℤ ℝ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact map_mul _ _ _

/-- The explicit Moore–Penrose inverse, as a real matrix. -/
noncomputable def N₀ : Matrix (Fin 5) (Fin 5) ℝ :=
  (1/3 : ℝ) • Nz.map (algebraMap ℤ ℝ)

theorem OMA.solution : type_of% @OMA.S_mo_509120.main := by
  intro M hM N h1 h2 h3 h4
  have hM' : M = Mz.map (algebraMap ℤ ℝ) := by
    rw [hM]
    symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Mz, Matrix.map_apply]
  have key1r : Mz.map (algebraMap ℤ ℝ) * Nz.map (algebraMap ℤ ℝ) * Mz.map (algebraMap ℤ ℝ)
      = (3 : ℝ) • Mz.map (algebraMap ℤ ℝ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, z1]
    exact mapsmul 3 Mz
  have key2r : Nz.map (algebraMap ℤ ℝ) * Mz.map (algebraMap ℤ ℝ) * Nz.map (algebraMap ℤ ℝ)
      = (3 : ℝ) • Nz.map (algebraMap ℤ ℝ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, z2]
    exact mapsmul 3 Nz
  have key3r : (Mz.map (algebraMap ℤ ℝ) * Nz.map (algebraMap ℤ ℝ)).transpose
      = Mz.map (algebraMap ℤ ℝ) * Nz.map (algebraMap ℤ ℝ) := by
    rw [← Matrix.map_mul, ← Matrix.transpose_map, z3, Matrix.map_mul]
  have key4r : (Nz.map (algebraMap ℤ ℝ) * Mz.map (algebraMap ℤ ℝ)).transpose
      = Nz.map (algebraMap ℤ ℝ) * Mz.map (algebraMap ℤ ℝ) := by
    rw [← Matrix.map_mul, ← Matrix.transpose_map, z4, Matrix.map_mul]
  have r1 : M * N₀ * M = M := by
    rw [hM']
    simp only [N₀]
    rw [Matrix.mul_smul, Matrix.smul_mul, key1r]
    simp [smul_smul]
  have r2 : N₀ * M * N₀ = N₀ := by
    rw [hM']
    simp only [N₀]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, key2r]
    simp [smul_smul]
  have r3 : (M * N₀).transpose = M * N₀ := by
    rw [hM']
    simp only [N₀]
    rw [Matrix.mul_smul, Matrix.transpose_smul, key3r]
  have r4 : (N₀ * M).transpose = N₀ * M := by
    rw [hM']
    simp only [N₀]
    rw [Matrix.smul_mul, Matrix.transpose_smul, key4r]
  have hN : N = N₀ := penrose_unique M N N₀ h1 h2 h3 h4 r1 r2 r3 r4
  have zsumr : ∑ i, ∑ j, (algebraMap ℤ ℝ) (Nz i j) = (algebraMap ℤ ℝ) 4 := by
    exact_mod_cast zsum
  have hsum : ∑ i, ∑ j, N i j = 4/3 := by
    rw [hN]
    simp only [N₀, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum, zsumr]
    norm_num
  refine ⟨hsum, ?_⟩
  intro ⟨k, hk⟩
  rw [hsum] at hk
  have hk3 : (3 : ℝ) * k = 4 := by
    rw [← hk]
    norm_num
  have hkz : (3 * k : ℤ) = 4 := by exact_mod_cast hk3
  omega
