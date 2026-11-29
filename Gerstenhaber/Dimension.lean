module

public import Gerstenhaber.Fiber
public import Gerstenhaber.Filtration
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! Wadsworth's dimension inequality for a polynomial action over a principal ideal ring. -/
public section

namespace Gerstenhaber.Action

open Module Polynomial Submodule
open scoped Pointwise

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra R S] [Algebra K S] [IsScalarTower K R S] [IsPrincipalIdealRing R]
  [Module.Finite K S]

/-- For a monogenic extension of a principal ideal ring, the dimension of the
effective scalar algebra of a finite-dimensional representation is at most its dimension. -/
theorem dimension_bound (b : S) (hb : Function.Surjective (aeval (R := R) b))
    (M : Type*) [AddCommGroup M] [Module K M] [Module R M] [Module S M]
    [IsScalarTower K R M] [IsScalarTower K S M] [IsScalarTower R S M] [Module.Finite K M] :
    finrank K (S ⧸ Module.annihilator S M) ≤ finrank K M := by
  classical
  induction hdim : finrank K M using Nat.strong_induction_on generalizing M with
  | h d ih =>
    cases subsingleton_or_nontrivial M with
    | inl h =>
      rw [Module.annihilator_eq_top_iff.mpr h]
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le d
    | inr h =>
      have hproper : Module.annihilator R M ≠ ⊤ :=
        fun ht => (not_subsingleton M) (Module.annihilator_eq_top_iff.mp ht)
      obtain ⟨I, hI, hAI⟩ := Ideal.exists_le_maximal _ hproper
      let p := Submodule.IsPrincipal.generator I
      let a := algebraMap R S p
      let N := a • (⊤ : Submodule S M)
      let P := I • (⊤ : Submodule R M)
      let : Module.Finite R M := Module.Finite.of_restrictScalars_finite K R M
      have hP : P ≠ ⊤ := by
        intro ht
        obtain ⟨u, hu, hzero⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
          (⊤ : Submodule R M) Module.Finite.fg_top ht.ge
        have humem := hAI (Module.mem_annihilator.mpr (fun m => hzero m (by trivial)))
        exact hI.ne_top (I.eq_top_iff_one.mpr (by simpa using I.sub_mem humem hu))
      have hsame : N.restrictScalars R = P := by
        ext m
        rw [show P = p • (⊤ : Submodule R M) by
          rw [← ideal_span_singleton_smul, Ideal.span_singleton_generator]]
        change m ∈ a • (⊤ : Submodule S M) ↔ _
        simp [mem_smul_pointwise_iff_exists, a, algebraMap_smul]
      have hsmall : finrank K N < d := by
        rw [← hdim]
        apply Submodule.finrank_lt (s := N.restrictScalars K)
        intro ht
        apply hP
        rw [← hsame, Submodule.restrictScalars_eq_top_iff]
        exact (Submodule.restrictScalars_eq_top_iff K S M).mp ht
      let : Module.Finite K N := inferInstanceAs (Module.Finite K (N.restrictScalars K))
      have hrec := ih _ hsmall N rfl
      have hfib := fiber_bound (K := K) (M := M) I b hb
      have hmap : I.map (algebraMap R S) = Ideal.span {a} := by
        conv_lhs => rw [← Ideal.span_singleton_generator I, Ideal.map_span, Set.image_singleton]
      rw [hmap] at hfib
      have hsum := (P.restrictScalars K).finrank_quotient_add_finrank
      change finrank K (M ⧸ P) + finrank K P = finrank K M at hsum
      have heq : finrank K N = finrank K P := by
        change finrank K (N.restrictScalars R) = _
        rw [hsame]
      rw [← heq, hdim] at hsum
      rw [dimension_step (K := K) (M := M) a]
      change finrank K (S ⧸ Module.annihilator S N) + _ ≤ _
      dsimp only [P] at hsum
      omega

end Gerstenhaber.Action
