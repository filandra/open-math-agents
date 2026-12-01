import OMAStatements.S_mo_160530

open OMA.S_mo_160530

set_option maxRecDepth 200000 in

theorem sgn_eq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem sgn_self (a : Bool) : sgn a * sgn a = 1 := by
  cases a <;> simp [sgn]

theorem dot_flip (a b σ : Fin 4 → Bool) :
    dot (fun j => a j == σ j) (fun j => b j == σ j) = dot a b := by
  simp only [dot]
  apply Finset.sum_congr rfl
  intro k _
  rw [sgn_eq, sgn_eq]
  linear_combination sgn (a k) * sgn (b k) * sgn_self (σ k)

theorem dot_flip2 (r M σ : Fin 4 → Bool) :
    dot (fun j => r j == σ j) M = dot r (fun j => M j == σ j) := by
  simp only [dot, sgn_eq]
  apply Finset.sum_congr rfl
  intro k _
  ring

def H : Fin 4 → Fin 4 → Bool :=
  ![![true, true, true, true], ![true, true, false, false],
    ![true, false, true, false], ![true, false, false, true]]

theorem H_ortho : Ortho H := by
  show ∀ i j : Fin 4, i ≠ j → dot (H i) (H j) = 0
  decide

theorem H_noext : ¬ ∃ r : Fin 4 → Bool, ∀ i, dot r (H i) = 0 := by decide

set_option maxRecDepth 200000 in
theorem ext0 : ∀ M : Fin 0 → Fin 4 → Bool,
    (∀ i l : Fin 0, i ≠ l → dot (M i) (M l) = 0) →
    ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by decide

set_option maxRecDepth 200000 in
theorem ext1 : ∀ M : Fin 1 → Fin 4 → Bool, (∀ j : Fin 4, M 0 j) →
    (∀ i l : Fin 1, i ≠ l → dot (M i) (M l) = 0) →
    ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by decide

set_option maxRecDepth 200000 in
theorem ext2 : ∀ M : Fin 2 → Fin 4 → Bool, (∀ j : Fin 4, M 0 j) →
    (∀ i l : Fin 2, i ≠ l → dot (M i) (M l) = 0) →
    ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by decide

set_option maxRecDepth 200000 in
theorem ext3 : ∀ M : Fin 3 → Fin 4 → Bool, (∀ j : Fin 4, M 0 j) →
    (∀ i l : Fin 3, i ≠ l → dot (M i) (M l) = 0) →
    ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by decide

theorem extend_of_ortho {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3)
    (M : Fin m → Fin 4 → Bool) (hM : Ortho M) :
    ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by
  rcases hm with rfl | rfl | rfl
  · have hfirst : ∀ j : Fin 4, (M 0 j == M 0 j) = true := fun j => by simp
    have hMo' : ∀ i l : Fin 1, i ≠ l →
        dot (fun j => M i j == M 0 j) (fun j => M l j == M 0 j) = 0 := by
      intro i l hil
      rw [dot_flip]
      exact hM i l hil
    obtain ⟨r', hr'⟩ := ext1 (fun i j => M i j == M 0 j) hfirst hMo'
    refine ⟨fun j => r' j == M 0 j, fun i => ?_⟩
    rw [dot_flip2]
    exact hr' i
  · have hfirst : ∀ j : Fin 4, (M 0 j == M 0 j) = true := fun j => by simp
    have hMo' : ∀ i l : Fin 2, i ≠ l →
        dot (fun j => M i j == M 0 j) (fun j => M l j == M 0 j) = 0 := by
      intro i l hil
      rw [dot_flip]
      exact hM i l hil
    obtain ⟨r', hr'⟩ := ext2 (fun i j => M i j == M 0 j) hfirst hMo'
    refine ⟨fun j => r' j == M 0 j, fun i => ?_⟩
    rw [dot_flip2]
    exact hr' i
  · have hfirst : ∀ j : Fin 4, (M 0 j == M 0 j) = true := fun j => by simp
    have hMo' : ∀ i l : Fin 3, i ≠ l →
        dot (fun j => M i j == M 0 j) (fun j => M l j == M 0 j) = 0 := by
      intro i l hil
      rw [dot_flip]
      exact hM i l hil
    obtain ⟨r', hr'⟩ := ext3 (fun i j => M i j == M 0 j) hfirst hMo'
    refine ⟨fun j => r' j == M 0 j, fun i => ?_⟩
    rw [dot_flip2]
    exact hr' i

theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  refine ⟨⟨H, H_ortho, H_noext⟩, fun m hm => ?_⟩
  by_contra hlt
  simp only [Set.mem_setOf_eq] at hm
  obtain ⟨M, hMo, hMn⟩ := hm
  have hm4 : m < 4 := by omega
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · exact absurd (ext0 M hMo) hMn
  · exact absurd (extend_of_ortho (by omega) M hMo) hMn
  · exact absurd (extend_of_ortho (by omega) M hMo) hMn
  · exact absurd (extend_of_ortho (by omega) M hMo) hMn
