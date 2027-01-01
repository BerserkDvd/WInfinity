module

public import W1Infinity.Yangian.Raised
public import W1Infinity.Yangian.Shifted.Image

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring
import VertexAlgebraTools.Algebra.Eigenvectors

/-!
# The highest line for the shifted subalgebra

Over a field containing the rationals, in a simple highest weight module of the affine
Yangian every nonzero subspace stable under the lowering and Cartan operators contains
the highest vector (`Relations.highest_mem`). At scalar level this gives the simplicity
of the cyclic module for the M2 algebra (`Shifted.m2_highest_mem`).
No finiteness of the weight spaces is needed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {σ₂ σ₃ : K} {E F Ψ : ℕ → Module.End K M} {v : M} {w : ℕ → K}

namespace Relations

variable (h : Relations σ₂ σ₃ E F Ψ)
include h

private theorem raisedFrom_top
    (simple : ∀ S : Submodule K M, S ≠ ⊥ → (∀ j, ∀ x ∈ S, E j x ∈ S) →
      (∀ j, ∀ x ∈ S, F j x ∈ S) → (∀ j, ∀ x ∈ S, Ψ j x ∈ S) → S = ⊤)
    {N : Submodule K M} (hne : N ≠ ⊥) (hf : ∀ j, ∀ x ∈ N, F j x ∈ N)
    (hp : ∀ j, ∀ x ∈ N, Ψ j x ∈ N) : ⨆ n, raisedFrom E N n = ⊤ := by
  let S := ⨆ n, raisedFrom E N n
  have hle (n : ℕ) : raisedFrom E N n ≤ S := le_iSup _ n
  have he (j : ℕ) : S ≤ S.comap (E j) :=
    iSup_le fun n _ hx => hle _ (apply_mem_raisedFrom j n hx)
  apply simple S (fun e => hne (bot_unique (e ▸ (show N ≤ S from hle 0)))) he
  · intro j
    change S ≤ S.comap (F j)
    refine iSup_le fun n => ?_
    induction n with
    | zero => exact fun x hx => hle 0 (hf j x hx)
    | succ n ih =>
      refine raisedFrom_succ_le fun i x hx => ?_
      have e := LinearMap.congr_fun (h.ef i j) x
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at e
      have d : F j (E i x) = E i (F j x) - Ψ (i + j) x := by rw [← e, sub_sub_cancel]
      rw [Submodule.mem_comap, d]
      exact S.sub_mem (he i (ih hx)) (hle n (h.psi_mem_raisedFrom hp n _ x hx))
  · intro j
    exact (iSup_le fun n x hx => hle n (h.psi_mem_raisedFrom hp n j x hx) : S ≤ S.comap (Ψ j))

private theorem raise_eigen (j : ℕ) {x : M} {c : K} (hx : Ψ 2 x = c • x) :
    Ψ 2 (E j x) = (c + 2) • E j x := by
  have e := LinearMap.congr_fun (h.psi2_e j) x
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx, map_smul,
    LinearMap.smul_apply] at e
  rw [add_smul, add_comm, ← e, sub_add_cancel]

/-- Every nonzero subspace stable under the lowering and Cartan operators in a simple
highest weight representation contains the highest vector. -/
theorem highest_mem [Algebra ℚ K]
    (simple : ∀ S : Submodule K M, S ≠ ⊥ → (∀ j, ∀ x ∈ S, E j x ∈ S) →
      (∀ j, ∀ x ∈ S, F j x ∈ S) → (∀ j, ∀ x ∈ S, Ψ j x ∈ S) → S = ⊤)
    (hv : v ≠ 0) (hvf : ∀ j, F j v = 0) (hvp : ∀ j, Ψ j v = w j • v)
    {N : Submodule K M} (hne : N ≠ ⊥) (hf : ∀ j, ∀ x ∈ N, F j x ∈ N)
    (hp : ∀ j, ∀ x ∈ N, Ψ j x ∈ N) : v ∈ N := by
  have _ : CharZero K := algebraRat.charZero K
  let c := fun n : ℕ => w 2 + (n : K) * 2
  let P := fun n : ℕ => (Ψ 2).eigenspace (c n)
  have hs : ⨆ n, raised E v n = ⊤ := by
    apply h.raisedFrom_top simple (mt Submodule.span_singleton_eq_bot.mp hv)
    · intro j x hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hvf, smul_zero]
      exact zero_mem _
    · intro j x hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hvp]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have le (j n : ℕ) : P n ≤ (P (n + 1)).comap (E j) := by
    intro x hx
    change E j x ∈ (Ψ 2).eigenspace (c (n + 1))
    rw [Module.End.mem_eigenspace_iff, show c (n + 1) = c n + 2 by
      simp only [c, Nat.cast_succ]; ring]
    exact h.raise_eigen j (Module.End.mem_eigenspace_iff.mp hx)
  have full : ⊤ ≤ ⨆ n, P n := by
    rw [← hs]
    apply iSup_mono
    intro n
    induction n with
    | zero =>
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Module.End.mem_eigenspace_iff.mpr (by simpa [c] using hvp 2)
    | succ n ih => exact raised_succ_le fun j _ hx => le j n (ih hx)
  let U := ⨆ n : ℕ, P (n + 1)
  have allE (j : ℕ) : ⊤ ≤ U.comap (E j) :=
    full.trans (iSup_le fun n _ hx => Submodule.mem_iSup_of_mem n (le j n hx))
  have cover : ⊤ ≤ N ⊔ U := by
    rw [← h.raisedFrom_top simple hne hf hp]
    refine iSup_le fun n => ?_
    cases n with
    | zero => exact le_sup_left
    | succ n => exact raisedFrom_succ_le fun j x _ => (show U ≤ N ⊔ U from le_sup_right) (allE j (by trivial))
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp (cover (Submodule.mem_top (x := v)))
  refine VertexAlgebraTools.mem_of_add_mem (μ := fun n => c (n + 1)) ?_ (hp 2)
    (hvp 2) (U.neg_mem hy) ?_
  · intro n
    exact (add_ne_left.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) two_ne_zero))
  · rw [← e, add_neg_cancel_right]
    exact hx

end Relations

namespace Shifted

open AffineYangian

variable [Algebra ℚ K] (ρ : AffineYangian σ₂ σ₃ →ₐ[K] Module.End K M)

/-- In a simple highest weight module of scalar level every nonzero M2 submodule
contains the highest vector, so the cyclic M2 submodule that it generates is simple. -/
theorem m2_highest_mem {z : K} (hz : ρ (psi σ₂ σ₃ 0) = algebraMap K (Module.End K M) z)
    (simple : ∀ S : Submodule K M, S ≠ ⊥ → (∀ y, ∀ x ∈ S, ρ y x ∈ S) → S = ⊤)
    (hv : v ≠ 0) (hvf : ∀ j, ρ (f σ₂ σ₃ j) v = 0) (hvp : ∀ j, ρ (psi σ₂ σ₃ j) v = w j • v)
    {N : Submodule K M} (hne : N ≠ ⊥) (hN : ∀ a, ∀ x ∈ N, ρ (m2ToYangian σ₂ σ₃ a) x ∈ N) : v ∈ N := by
  have keep (y : AffineYangian σ₂ σ₃) (hy : y ∈ shifted σ₂ σ₃) : ∀ x ∈ N, ρ y x ∈ N := by
    have h : ρ y ∈ (shifted σ₂ σ₃).map ρ := ⟨y, hy, rfl⟩
    rw [map_shifted_of_level ρ hz] at h
    obtain ⟨a, ha⟩ := h
    rw [← ha]
    exact hN a
  obtain ⟨_, hf, hp⟩ := shifted_le_iff.mp (le_refl (shifted σ₂ σ₃))
  refine ((relations σ₂ σ₃).map ρ).highest_mem ?_ hv hvf hvp hne
    (fun j => keep _ (hf j)) (fun j => keep _ (hp j))
  intro S hs he hf' hp'
  apply simple S hs
  intro y
  induction y using AffineYangian.induction with
  | scalar r => intro x hx; rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact S.smul_mem r hx
  | he j => exact he j
  | hf j => exact hf' j
  | hpsi j => exact hp' j
  | add a b ha hb =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (ha x hx) (hb x hx)
  | mul a b ha hb =>
    intro x hx
    rw [map_mul, mul_apply_eq_comp]
    exact ha _ (hb x hx)

end Shifted

end W1Infinity.Yangian
