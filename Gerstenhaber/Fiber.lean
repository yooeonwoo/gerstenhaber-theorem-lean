module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A dimension bound on a residue field fiber of a monogenic algebra action. -/

public section

namespace Gerstenhaber
namespace Action

open Polynomial Module Submodule
open scoped Pointwise

variable {K R S M : Type*} [Field K] [CommRing R] [CommRing S]
  [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- A polynomial identity on a stable submodule is an identity for scalar action there. -/
private theorem restriction_apply (s : S) (W : Submodule R M) (hs : ∀ m : M, m ∈ W → s • m ∈ W)
    (f : R[X]) (m : W) :
    ((aeval (((Algebra.lsmul R R M s).restrict (p := W) (q := W) hs)) f) m : M) = (aeval s f) • m.val := by
  let g := (Algebra.lsmul R R M s).restrict (p := W) (q := W) hs
  have hp (n : ℕ) : ((g ^ n) m : M) = (s ^ n) • m.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, mul_smul, ← ih]
      rfl
  induction f using Polynomial.induction_on' with
  | add f h hf hh => simp [map_add, add_smul, hf, hh]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, LinearMap.smul_apply, Submodule.coe_smul]
    change r • ((g ^ n) m : M) = (r • s ^ n) • (m : M)
    rw [hp, smul_assoc]

/-- A relation of degree at most the size of a generating set modulo a maximal ideal.
The multiplier `u ≡ 1` allows the generators to be lifted before applying Cayley–Hamilton. -/
theorem fiber_relation [Module.Finite R M] (I : Ideal R) [I.IsMaximal] (b : S) :
    ∃ (u : R) (F : R[X]), u - 1 ∈ I ∧ F.Monic ∧
      F.natDegree ≤ finrank (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) ∧
      u • aeval (u • b) F ∈ Module.annihilator S M := by
  classical
  let P := I • (⊤ : Submodule R M)
  let E := R ⧸ I
  let : Field E := Ideal.Quotient.field I
  let : Module.Finite E (M ⧸ P) := Module.Finite.of_restrictScalars_finite R _ _
  let v := Module.finBasis E (M ⧸ P)
  let w := fun i => Function.surjInv P.mkQ_surjective (v i)
  let W := span R (Set.range w)
  have hw (i) : P.mkQ (w i) = v i := Function.surjInv_eq P.mkQ_surjective _
  have hW : W ⊔ P = ⊤ := by
    rw [sup_comm]
    apply (Submodule.map_mkQ_eq_top P W).mp
    unfold W
    rw [Submodule.map_span, ← Set.range_comp]
    have : P.mkQ ∘ w = v := funext hw
    rw [this, ← Submodule.restrictScalars_span R E (by exact Ideal.Quotient.mk_surjective),
      v.span_eq, restrictScalars_top]
  obtain ⟨u, hu, hUW⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I) (N := W) (N' := (⊤ : Submodule R M)) Module.Finite.fg_top le_rfl hW.ge
  have huW (m : M) : u • m ∈ W := hUW (Submodule.smul_mem_pointwise_smul m u _ (by trivial))
  have hstable (m : M) (_ : m ∈ W) : (u • b) • m ∈ W := by
    rw [smul_assoc]; exact huW _
  let : Module.Finite R W := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range w))
  obtain ⟨F, hmon, hdeg, hzero⟩ := LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero R
    ((Algebra.lsmul R R M (u • b)).restrict (p := W) (q := W) hstable)
  refine ⟨u, F, hu, hmon, ?_, ?_⟩
  · rw [hdeg, Submodule.spanFinrank_top]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range w)).trans
      (by
        have inj : Function.Injective w := (Function.injective_surjInv P.mkQ_surjective).comp v.injective
        simp [Set.ncard_range_of_injective inj, E, P])
  · apply Module.mem_annihilator.mpr
    intro m
    have H := restriction_apply (u • b) W hstable F ⟨u • m, huW m⟩
    rw [hzero] at H
    simpa [smul_assoc, smul_comm (aeval (u • b) F) u] using H.symm


/-- The scalar algebra acting on the fiber needs at most as many residue-field
dimensions as the module itself. -/
theorem fiber_bound [Algebra K R] [Algebra K S] [IsScalarTower K R S]
    [Module K M] [IsScalarTower K R M] [Module.Finite R M]
    (I : Ideal R) [I.IsMaximal] (b : S) (hb : Function.Surjective (aeval (R := R) b)) :
    finrank K (S ⧸ (Module.annihilator S M ⊔ I.map (algebraMap R S))) ≤
      finrank K (M ⧸ I • (⊤ : Submodule R M)) := by
  classical
  let J := Module.annihilator S M ⊔ I.map (algebraMap R S)
  let E := R ⧸ I
  let Q := S ⧸ J
  let P := M ⧸ I • (⊤ : Submodule R M)
  let : Field E := Ideal.Quotient.field I
  let : Algebra E Q := Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp
    (show I.map (algebraMap R S) ≤ J from le_sup_right))
  let : IsScalarTower R E Q := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower K E Q := IsScalarTower.to₁₃₄ K R E Q
  let : IsScalarTower K E P := IsScalarTower.to₁₃₄ K R E P
  let π := Ideal.Quotient.mkₐ R J
  obtain ⟨u, F, hu, hF, hdeg, hann⟩ := fiber_relation (M := M) I b
  have hu₁ : algebraMap R E u = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one (algebraMap R E), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
  have hu₂ : algebraMap R Q u = 1 := by
    rw [IsScalarTower.algebraMap_apply R E Q, hu₁, map_one]
  have huπ (s : S) : π (u • s) = π s := by
    rw [map_smul, Algebra.smul_def, hu₂, one_mul]
  let G := F.map (algebraMap R E)
  have root : aeval (π b) G = 0 := by
    have hz : π (u • aeval (u • b) F) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show Module.annihilator S M ≤ J from le_sup_left) hann)
    rw [huπ, ← Polynomial.aeval_algHom_apply, huπ] at hz
    simpa only [G, Polynomial.aeval_map_algebraMap] using hz
  let φ := AdjoinRoot.liftAlgHom G (Algebra.ofId E Q) (π b) root
  have onto : Function.Surjective φ := by
    intro z
    obtain ⟨s, rfl⟩ := (Ideal.Quotient.mk_surjective (I := J)) z
    obtain ⟨f, rfl⟩ := hb s
    refine ⟨AdjoinRoot.mk G (f.map (algebraMap R E)), ?_⟩
    change aeval (π b) (f.map (algebraMap R E)) = π (aeval b f)
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply]
  let : Module.Finite E (AdjoinRoot G) := (AdjoinRoot.powerBasis (hF.map (algebraMap R E)).ne_zero).finite
  have h := LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap) onto
  change finrank E Q ≤ finrank E (E[X] ⧸ Ideal.span {G}) at h
  rw [finrank_quotient_span_eq_natDegree, hF.natDegree_map] at h
  change finrank K Q ≤ finrank K P
  rw [← Module.finrank_mul_finrank K E Q, ← Module.finrank_mul_finrank K E P]
  exact Nat.mul_le_mul_left _ (h.trans hdeg)

end Action
end Gerstenhaber
