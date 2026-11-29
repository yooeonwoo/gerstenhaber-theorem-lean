module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.StdBasis

@[expose] public section

namespace Gerstenhaber

-- This upstream section binder fixes the universe name recorded in the theorem signature.
variable {K : Type*} [Field K] {n : ℕ}

theorem exists_finrank_adjoin_quadruple_gt (K : Type*) [Field K] :
    ∃ A B C D : Matrix (Fin 4) (Fin 4) K,
      ({A, B, C, D} : Set (Matrix (Fin 4) (Fin 4) K)).Pairwise Commute ∧
      4 < Module.finrank K (Algebra.adjoin K {A, B, C, D}) := by
  classical
  let e := fun (i j : Fin 4) => Matrix.single i j (1 : K)
  let G : Set (Matrix (Fin 4) (Fin 4) K) := {e 0 2, e 0 3, e 1 2, e 1 3}
  let S := Algebra.adjoin K G
  refine ⟨e 0 2, e 0 3, e 1 2, e 1 3, ?_, ?_⟩
  · have vanish (x y : Matrix (Fin 4) (Fin 4) K) (hx : x ∈ G) (hy : y ∈ G) :
        x * y = 0 := by
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        apply Matrix.single_mul_single_of_ne <;> decide
    exact fun x hx y hy _ => (vanish x y hx hy).trans (vanish y x hy hx).symm
  · let read : S →ₗ[K] (Fin 5 → K) :=
      { toFun := fun m => ![m.val 0 0, m.val 0 2, m.val 0 3, m.val 1 2, m.val 1 3]
        map_add' := by intros; ext i; fin_cases i <;> rfl
        map_smul' := by intros; ext i; fin_cases i <;> rfl }
    have onto : Function.Surjective read := by
      intro c
      let lift (i j : Fin 4) (h : e i j ∈ G) : S := ⟨e i j, Algebra.subset_adjoin h⟩
      refine ⟨c 0 • 1 + c 1 • lift 0 2 (by simp [G]) + c 2 • lift 0 3 (by simp [G]) +
        c 3 • lift 1 2 (by simp [G]) + c 4 • lift 1 3 (by simp [G]), ?_⟩
      ext i
      fin_cases i <;> simp [read, lift, e]
    let : Module.Finite K S := Module.Finite.of_injective S.val.toLinearMap Subtype.val_injective
    have h := LinearMap.finrank_le_finrank_of_surjective onto
    change 5 ≤ Module.finrank K S
    simpa using h

end Gerstenhaber
