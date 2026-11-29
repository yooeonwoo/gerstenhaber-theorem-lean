module

public import Gerstenhaber.Dimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Algebra.Polynomial.FieldDivision

public section

namespace Gerstenhaber

open Polynomial Module
open scoped IsMulCommutative

variable {K : Type*} [Field K] {n : ℕ}

theorem finrank_adjoin_pair_le (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B) :
    Module.finrank K (Algebra.adjoin K {A, B}) ≤ n := by
  classical
  let S := Algebra.adjoin K ({A, B} : Set (Matrix (Fin n) (Fin n) K))
  have hcomm : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    intro x hx y hy _
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [Commute.refl _, hAB, hAB.symm, Commute.refl _])
  let a : S := ⟨A, Algebra.subset_adjoin (by simp)⟩
  let b : S := ⟨B, Algebra.subset_adjoin (by simp)⟩
  let : Module.Finite K S := Module.Finite.of_injective S.val.toLinearMap Subtype.val_injective
  let : Algebra K[X] S := (aeval a).toRingHom.toAlgebra
  let : IsScalarTower K K[X] S := IsScalarTower.of_algebraMap_eq fun k => (aeval a).commutes k |>.symm
  have gen : Function.Surjective (aeval (R := K[X]) b) := by
    let T := (aeval (R := K[X]) b).range.restrictScalars K
    have hall : S ≤ T.map S.val := by
      apply Algebra.adjoin_le
      intro z hz
      rcases hz with rfl | rfl
      · refine ⟨a, ⟨C X, ?_⟩, rfl⟩
        change aeval b (C (X : K[X])) = a
        rw [aeval_C]
        exact aeval_X a
      · exact ⟨b, ⟨X, aeval_X b⟩, rfl⟩
    intro s
    obtain ⟨t, ⟨F, hF⟩, ht⟩ := hall s.prop
    exact ⟨F, hF.trans (Subtype.ext ht)⟩
  let V := Fin n → K
  let ρ : S →ₐ[K] Module.End K V := Matrix.toLinAlgEquiv'.toAlgHom.comp S.val
  let : Module S V := Module.compHom V ρ.toRingHom
  let : Module K[X] V := Module.compHom V (algebraMap K[X] S)
  let : IsScalarTower K[X] S V := IsScalarTower.of_compHom _ _ _
  let : IsScalarTower K S V := IsScalarTower.of_algebraMap_smul fun k v => by
    change ρ (algebraMap K S k) v = _
    rw [ρ.commutes]
    rfl
  let : IsScalarTower K K[X] V := IsScalarTower.to₁₂₄ K K[X] S V
  have faithful : FaithfulSMul S V := ⟨fun {s t} h => by
    apply Subtype.ext
    apply Matrix.toLinAlgEquiv'.injective
    exact LinearMap.ext h⟩
  have h := Action.dimension_bound (K := K) b gen V
  rw [Module.annihilator_eq_bot.mpr faithful, (AlgEquiv.quotientBot K S).toLinearEquiv.finrank_eq] at h
  simpa [V] using h

end Gerstenhaber
