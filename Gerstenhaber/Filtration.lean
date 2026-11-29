module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Module.Torsion.Basic

/-! One step of the filtration by a principal scalar. -/
public section

namespace Gerstenhaber.Action

open Module Submodule
open scoped Pointwise

variable {K S M : Type*} [Field K] [CommRing S] [Algebra K S] [Module.Finite K S]
    [AddCommGroup M] [Module S M]

/-- Multiplying by `p` identifies the algebra seen by `pM` with the image of
multiplication by `p` in the algebra seen by `M`. -/
theorem dimension_step (p : S) :
    finrank K (S ⧸ Module.annihilator S M) =
      finrank K (S ⧸ Module.annihilator S ↥(p • (⊤ : Submodule S M))) +
      finrank K (S ⧸ (Module.annihilator S M ⊔ Ideal.span {p})) := by
  classical
  let D := Module.annihilator S M
  let N := p • (⊤ : Submodule S M)
  let J := D ⊔ Ideal.span {p}
  let g := (Ideal.Quotient.mkₐ K D).toLinearMap.comp (LinearMap.mul K S p)
  let π := (Ideal.Quotient.factorₐ K (show D ≤ J from le_sup_left)).toLinearMap
  have ker_g : LinearMap.ker g = (Module.annihilator S N).restrictScalars K := by
    ext a
    change Ideal.Quotient.mk D (p * a) = 0 ↔ a ∈ Module.annihilator S N
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator, Module.mem_annihilator]
    constructor
    · intro h x
      obtain ⟨y, _, hy⟩ := (mem_smul_pointwise_iff_exists x.val p ⊤).mp x.prop
      apply Subtype.ext
      change a • x.val = 0
      rw [← hy, ← mul_smul, mul_comm]
      exact h y
    · intro h x
      have hx := congrArg Subtype.val (h ⟨p • x, smul_mem_pointwise_smul x p ⊤ (by trivial)⟩)
      change a • (p • x) = 0 at hx
      simpa only [mul_comm p a, mul_smul] using hx
  have ker_π : LinearMap.ker π = LinearMap.range g := by
    ext z
    obtain ⟨s, rfl⟩ := (Ideal.Quotient.mk_surjective (I := D)) z
    change Ideal.Quotient.mk J s = 0 ↔ ∃ y, Ideal.Quotient.mk D (p * y) = Ideal.Quotient.mk D s
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hs
      obtain ⟨d, hd, c, hc, rfl⟩ := Submodule.mem_sup.mp hs
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hc
      exact ⟨y, by rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hd, zero_add]⟩
    · rintro ⟨y, hy⟩
      have h := Ideal.Quotient.eq.mp hy.symm
      exact (sub_add_cancel s (p * y)) ▸ J.add_mem ((show D ≤ J from le_sup_left) h)
        ((show Ideal.span {p} ≤ J from le_sup_right) (Ideal.mem_span_singleton.mpr (dvd_mul_right p y)))
  have onto : Function.Surjective π := fun z => by
    obtain ⟨s, rfl⟩ := (Ideal.Quotient.mk_surjective (I := J)) z
    exact ⟨Ideal.Quotient.mk D s, rfl⟩
  have hr := g.quotKerEquivRange.finrank_eq
  rw [ker_g] at hr
  have ht := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, ker_π, ← hr, add_comm] at ht
  exact ht.symm

end Gerstenhaber.Action
