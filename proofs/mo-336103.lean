import OMAStatements.S_mo_336103

open Pointwise

namespace OMA

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  have key : ∀ X : Finset (Equiv.Perm (Fin 3)), 4 ≤ X.card → X * X * X = Finset.univ := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 2000000 in
    decide
  refine ⟨?_, ?_⟩
  · intro X hlt _hcl
    exact key X (by omega)
  · intro t ht
    by_contra hcon
    push Not at hcon
    have hX0card : ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} :
        Finset (Equiv.Perm (Fin 3))).card = 3 := by decide
    have hcov : ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2
        ∨ g = Equiv.swap 0 2 ∨ g = Equiv.swap 0 1 * Equiv.swap 1 2
        ∨ g = (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2) := by
      decide
    have hmem : ∀ g : Equiv.Perm (Fin 3), g ∈ Subgroup.closure
        (({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3))) := by
      intro g
      rcases hcov g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))
      · exact Subgroup.mul_mem _
            (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
              (Subgroup.subset_closure (by simp)))
            (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
              (Subgroup.subset_closure (by simp)))
    have hX0cl : Subgroup.closure
        (({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3))) = ⊤ :=
      SetLike.ext' (by ext g; exact ⟨fun _ => Subgroup.mem_top g, fun _ => hmem g⟩)
    have hX0ne : ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) *
        ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) *
        ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) ≠
        Finset.univ := by
      intro h
      have h1 : (1 : Equiv.Perm (Fin 3)) ∈
          ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) *
          ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) *
          ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) := by
        rw [h]; exact Finset.mem_univ _
      exact (by decide : ¬ ((1 : Equiv.Perm (Fin 3)) ∈
          ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) *
          ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) *
          ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))))) h1
    have hprod := ht _ (by omega) hX0cl
    exact hX0ne hprod

end OMA
