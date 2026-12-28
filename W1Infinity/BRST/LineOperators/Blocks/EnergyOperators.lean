module

public import W1Infinity.BRST.Cohomology.TensorSubspaces
public import W1Infinity.BRST.Fields

import W1Infinity.BRST.Weyl.LettersElimination
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Energy operators on vertex superalgebras and their tensor products

An *energy operator* on a vertex superalgebra `A` over a field of characteristic zero is a diagonalizable operator `E`
with the eigenvalues `0, 1, 2, …` that preserves the parity and satisfies

    E(x₍ₙ₎y) = (Ex)₍ₙ₎y + x₍ₙ₎(Ey) - 2(n+1) x₍ₙ₎y      (`IsEnergy`).

So `E` is twice a conformal weight, and the product `x₍ₙ₎y` of vectors of the energies `a` and `b` has the energy
`a + b - 2(n+1)` (`IsEnergy.prod_eq`). It vanishes if this number is negative (`IsEnergy.prod_eq_zero`).

* `LinearOPE.Weight.isEnergy`: conformal weights of the generators, in units of `1/2`, define an energy operator.
* `tensorSum E₁ E₂ = E₁ ⊗ 1 + 1 ⊗ E₂`, `IsEnergy.tensor`: the tensor product of two vertex superalgebras with energy
  operators has an energy operator.
* `HasEnergies E N`: the subspace `N` is spanned by eigenvectors of `E` with the eigenvalues `0, 1, 2, …`. The tensor
  product of two such subspaces has the same property (`HasEnergies.tensor`), and its vectors of the energy zero belong
  to the tensor product of the spaces of the vectors of the energy zero (`HasEnergies.mem_tmulSpan_zero`).
* `exists_killed`: let the operators `G_i` lower the energy. Then every nonzero subspace that is stable under all `G_i`
  contains a vector different from zero that is annihilated by all `G_i`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (tmulSpan tmul_mem_tmulSpan)
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-! ### Operators that lower the energy -/

section Killed

variable {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {E : Module.End K V}

/-- If the eigenvectors of an operator with the eigenvalues `0, 1, 2, …` span the space, then the operator has no
negative integers as eigenvalues. -/
theorem eq_zero_of_energy (htop : ⨆ n : ℕ, eigenspace E (n : K) = ⊤) {c : ℤ} (hc : c < 0) {v : V}
    (hv : E v = (c : K) • v) : v = 0 := by
  have h := eigenspace_eq_bot_of_iSup (f := E) (μ := fun n : ℕ => (n : K)) (fun _ => le_rfl) htop (c := (c : K))
    fun n h => by
      have h1 : ((n : ℤ) : K) = (c : K) := by exact_mod_cast h
      have h2 := Int.cast_injective h1
      omega
  exact (Submodule.mem_bot K).mp (h ▸ mem_eigenspace_iff.mpr hv)

/-- **Lowest vectors.** Let `E` be a diagonalizable operator with the eigenvalues `0, 1, 2, …`, and let the operators
`G i` lower the eigenvalue by the positive integers `d i`. Then every nonzero subspace that is stable under all `G i`
contains a vector different from zero that is annihilated by all `G i`. -/
theorem exists_killed (htop : ⨆ n : ℕ, eigenspace E (n : K) = ⊤) {G : ι → Module.End K V} {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) (hG : ∀ i v, E (G i v) = G i (E v) - (d i : K) • G i v) {N : Submodule K V}
    (hN : ∀ i, ∀ v ∈ N, G i v ∈ N) (h0 : N ≠ ⊥) : ∃ v ∈ N, v ≠ 0 ∧ ∀ i, G i v = 0 := by
  classical
  -- the sum of the eigenspaces with eigenvalues smaller than `k`
  let F : ℕ → Submodule K V := fun k => ⨆ n : Fin k, eigenspace E ((n : ℕ) : K)
  have hF : ∀ {n k : ℕ}, n < k → eigenspace E (n : K) ≤ F k := fun {n k} h =>
    le_iSup (fun n : Fin k => eigenspace E ((n : ℕ) : K)) ⟨n, h⟩
  have hmono : Monotone F := fun k k' h => iSup_le fun n => hF (n.2.trans_le h)
  have hGF : ∀ i k, ∀ v ∈ F (k + 1), G i v ∈ F k := fun i k v hv => by
    refine (iSup_le fun n w hw => ?_ : F (k + 1) ≤ (F k).comap (G i)) hv
    have h1 : E (G i w) = (((n : ℕ) - (d i : ℕ) : ℤ) : K) • G i w := by
      rw [hG, mem_eigenspace_iff.mp hw, map_smul, ← sub_smul]
      push_cast
      rfl
    rcases lt_or_ge (n : ℕ) (d i) with h | h
    · rw [Submodule.mem_comap, eq_zero_of_energy htop (by omega) h1]
      exact zero_mem _
    · have h2 := n.2
      have h3 := hd i
      refine hF (n := n - d i) (by omega) (mem_eigenspace_iff.mpr ?_)
      rw [h1, Nat.cast_sub h]
      push_cast
      rfl
  -- take a vector of `N` in the first possible subspace
  have hex : ∃ k, ∃ v ∈ N, v ≠ 0 ∧ v ∈ F k := by
    obtain ⟨v, hv, hv0⟩ := N.ne_bot_iff.mp h0
    have h1 : v ∈ ⨆ k, F k := by
      have h2 : ⨆ n : ℕ, eigenspace E (n : K) ≤ ⨆ k, F k := iSup_le fun n =>
        (hF (Nat.lt_succ_self n)).trans (le_iSup F _)
      rw [htop] at h2
      exact h2 trivial
    obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp h1
    exact ⟨k, v, hv, hv0, hk⟩
  obtain ⟨v, hv, hv0, hk⟩ := Nat.find_spec hex
  refine ⟨v, hv, hv0, fun i => ?_⟩
  rcases hf : Nat.find hex with _ | k
  · rw [hf] at hk
    have h1 : F 0 = ⊥ := iSup_of_empty _
    rw [h1, Submodule.mem_bot] at hk
    exact absurd hk hv0
  · rw [hf] at hk
    by_contra hne
    exact Nat.find_min hex (hf ▸ Nat.lt_succ_self k) ⟨_, hN i v hv, hne, hGF i k v hk⟩

end Killed

/-! ### Energy operators -/

section Energy

variable {K A : Type*} [Field K] [Algebra ℚ K] [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]

/-- **An energy operator** on a vertex superalgebra: a diagonalizable operator with the eigenvalues `0, 1, 2, …` that
preserves the parity, such that the energy of `x₍ₙ₎y` is the sum of the energies of `x` and `y` minus `2(n+1)`. -/
structure IsEnergy (E : Module.End K A) : Prop where
  /-- The operator preserves the parity. -/
  map_proj : ∀ (q : Parity) (x : A), E (proj (𝕜 := K) q x) = proj (𝕜 := K) q (E x)
  /-- The energy of a product. -/
  map_prod : ∀ (n : ℤ) (x y : A), E (prod (𝕜 := K) n x y) =
    prod (𝕜 := K) n (E x) y + prod (𝕜 := K) n x (E y) - ((2 * (n + 1) : ℤ) : K) • prod (𝕜 := K) n x y
  /-- The eigenvectors with the eigenvalues `0, 1, 2, …` span. -/
  top : ⨆ n : ℕ, eigenspace E (n : K) = ⊤

namespace IsEnergy

variable {E : Module.End K A} (hE : IsEnergy E)
include hE

/-- The energy of the product of two eigenvectors. -/
theorem prod_eq {a b : ℤ} {x y : A} (hx : E x = (a : K) • x) (hy : E y = (b : K) • y) (n : ℤ) :
    E (prod (𝕜 := K) n x y) = ((a + b - 2 * (n + 1) : ℤ) : K) • prod (𝕜 := K) n x y := by
  rw [hE.map_prod, hx, hy, map_smul, map_smul, LinearMap.smul_apply]
  push_cast
  module

/-- A product whose energy would be negative vanishes. -/
theorem prod_eq_zero {a b : ℤ} {x y : A} (hx : E x = (a : K) • x) (hy : E y = (b : K) • y) {n : ℤ}
    (h : a + b < 2 * (n + 1)) : prod (𝕜 := K) n x y = 0 := by
  have : CharZero K := algebraRat.charZero K
  exact eq_zero_of_energy hE.top (by omega) (hE.prod_eq hx hy n)

/-- The vacuum has the energy zero. -/
theorem map_vac : E (vac (𝕜 := K)) = 0 := by
  have h := hE.map_prod (-1) (vac (𝕜 := K)) (vac (𝕜 := K))
  rw [vac_neg_one, prod_vac_neg_one, vac_neg_one] at h
  simpa using h

/-- The translation operator raises the energy by two. -/
theorem map_T (x : A) : E (T (𝕜 := K) x) = T (𝕜 := K) (E x) + (2 : K) • T (𝕜 := K) x := by
  have h := hE.map_prod (-2) x (vac (𝕜 := K))
  rw [hE.map_vac, map_zero, add_zero, prod_neg_two_vac, prod_neg_two_vac] at h
  rw [h]
  push_cast
  module

/-- The spaces of the vectors of the energies `0, 1, 2, …` behave under products and derivatives as weight spaces. -/
theorem isWeightFamily : IsWeightFamily fun n : ℕ => eigenspace E (n : K) where
  prod {a b c x y} hx hy hc := by
    have h := hE.prod_eq (a := a) (b := b) (by exact_mod_cast mem_eigenspace_iff.mp hx)
      (by exact_mod_cast mem_eigenspace_iff.mp hy) (-1)
    rw [mem_eigenspace_iff, h, hc]
    push_cast
    congr 1
    ring
  T {a c x} hx hc := by
    rw [mem_eigenspace_iff, hE.map_T, mem_eigenspace_iff.mp hx, map_smul, hc]
    push_cast
    module

end IsEnergy

/-- **Conformal weights define an energy operator.** The weights are counted in units of `1/2`. -/
theorem LinearOPE.Weight.isEnergy {G : Type*} {D : LinearOPE K G} (w : Weight D) (hs : w.scale = 2) :
    IsEnergy (A := D.Voa) w.energy where
  map_proj q x := by
    have h : ∀ v : D.Voa, w.energy (Voa.parInv D v) = Voa.parInv D (w.energy v) := fun v => by
      refine Voa.linearMap_ext (f := w.energy ∘ₗ Voa.parInv D) (g := Voa.parInv D ∘ₗ w.energy) ?_
        (fun a m v _ hv => ?_) v
      · change w.energy (Voa.parInv D (Voa.vac D)) = Voa.parInv D (w.energy (Voa.vac D))
        rw [Voa.parInv_vac, w.energy_vac, map_zero]
      · change w.energy (Voa.parInv D v) = Voa.parInv D (w.energy v) at hv
        change w.energy (Voa.parInv D (Voa.op D a m v)) = Voa.parInv D (w.energy (Voa.op D a m v))
        rw [Voa.parInv_op, map_smul, w.energy_op, w.energy_op, hv, map_add, map_smul, Voa.parInv_op, Voa.parInv_op,
          smul_add, smul_comm]
    rw [Voa.proj_eq]
    change w.energy (oneHalf K • (x + sgn K q • Voa.parInv D x)) =
      oneHalf K • (w.energy x + sgn K q • Voa.parInv D (w.energy x))
    rw [map_smul, map_add, map_smul, h]
  map_prod n x y := by rw [w.energy_prod, hs]; rfl
  top := w.iSup_wtSpace

end Energy

/-! ### Tensor products -/

section Tensor

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The operator `E₁ ⊗ 1 + 1 ⊗ E₂` on a tensor product. -/
def tensorSum (E₁ : Module.End K V) (E₂ : Module.End K W) : Module.End K (V ⊗[K] W) :=
  E₁.rTensor W + E₂.lTensor V

variable {E₁ : Module.End K V} {E₂ : Module.End K W}

/-- The value of `E₁ ⊗ 1 + 1 ⊗ E₂` on a pure tensor. -/
theorem tensorSum_tmul (v : V) (w : W) : tensorSum E₁ E₂ (v ⊗ₜ w) = E₁ v ⊗ₜ w + v ⊗ₜ E₂ w := rfl

/-- The energies of the two factors add up. -/
theorem tensorSum_eq {a b : K} {v : V} {w : W} (hv : E₁ v = a • v) (hw : E₂ w = b • w) :
    tensorSum E₁ E₂ (v ⊗ₜ w) = (a + b) • v ⊗ₜ[K] w := by
  rw [tensorSum_tmul, hv, hw, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', add_smul]

/-- If `N₁` is contained in the sum of the subspaces `S₁ i`, and `N₂` in the sum of the subspaces `S₂ j`, then `N₁ ⊗ N₂`
is contained in the sum of the subspaces `S₁ i ⊗ S₂ j`. The terms are ordered by the number `k = i + j`. -/
theorem tmulSpan_le_iSup {N₁ : Submodule K V} {N₂ : Submodule K W} {S₁ : ℕ → Submodule K V}
    {S₂ : ℕ → Submodule K W} (h₁ : N₁ ≤ ⨆ n, S₁ n) (h₂ : N₂ ≤ ⨆ n, S₂ n) :
    tmulSpan N₁ N₂ ≤ ⨆ k : ℕ, ⨆ (x : ℕ × ℕ) (_ : x.1 + x.2 = k), tmulSpan (S₁ x.1) (S₂ x.2) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, w, hw, rfl⟩
  set P := ⨆ k : ℕ, ⨆ (x : ℕ × ℕ) (_ : x.1 + x.2 = k), tmulSpan (S₁ x.1) (S₂ x.2)
  have h3 : ∀ i j, tmulSpan (S₁ i) (S₂ j) ≤ P := fun i j =>
    (le_iSup₂_of_le (f := fun (x : ℕ × ℕ) (_ : x.1 + x.2 = i + j) => tmulSpan (S₁ x.1) (S₂ x.2)) (i, j) rfl
      le_rfl).trans (le_iSup (fun k : ℕ => ⨆ (x : ℕ × ℕ) (_ : x.1 + x.2 = k), tmulSpan (S₁ x.1) (S₂ x.2)) (i + j))
  have h4 : ∀ i, ∀ v ∈ S₁ i, ∀ w ∈ N₂, v ⊗ₜ[K] w ∈ P := fun i v hv w hw =>
    (iSup_le fun j w hw => h3 i j (tmul_mem_tmulSpan hv hw) :
      ⨆ j, S₂ j ≤ P.comap (TensorProduct.mk K V W v)) (h₂ hw)
  exact (iSup_le fun i v hv => h4 i v hv w hw :
    ⨆ i, S₁ i ≤ P.comap ((TensorProduct.mk K V W).flip w)) (h₁ hv)

/-- If the vectors of `S₁ i` have the energy `i`, and those of `S₂ j` the energy `j`, then the vectors of the sum of the
subspaces `S₁ i ⊗ S₂ j` with `i + j = k` have the energy `k`. -/
theorem iSup_le_eigenspace {S₁ : ℕ → Submodule K V} {S₂ : ℕ → Submodule K W}
    (h₁ : ∀ n, S₁ n ≤ eigenspace E₁ (n : K)) (h₂ : ∀ n, S₂ n ≤ eigenspace E₂ (n : K)) (k : ℕ) :
    ⨆ (x : ℕ × ℕ) (_ : x.1 + x.2 = k), tmulSpan (S₁ x.1) (S₂ x.2) ≤ eigenspace (tensorSum E₁ E₂) (k : K) := by
  refine iSup₂_le fun x hx => Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, w, hw, rfl⟩
  rw [SetLike.mem_coe, mem_eigenspace_iff, tensorSum_eq (mem_eigenspace_iff.mp (h₁ _ hv))
    (mem_eigenspace_iff.mp (h₂ _ hw)), ← hx, Nat.cast_add]

/-- **The subspace `N` is spanned by eigenvectors of `E`** with the eigenvalues `0, 1, 2, …` that belong to `N`. -/
def HasEnergies (E : Module.End K V) (N : Submodule K V) : Prop := N ≤ ⨆ n : ℕ, N ⊓ eigenspace E (n : K)

/-- If the eigenvectors of `E` span the whole space, then the whole space has this property. -/
theorem hasEnergies_top (h : ⨆ n : ℕ, eigenspace E₁ (n : K) = ⊤) : HasEnergies E₁ ⊤ := by
  simp only [HasEnergies, top_inf_eq]
  exact h.ge

/-- **The tensor product of two subspaces that are spanned by eigenvectors** is spanned by eigenvectors of
`E₁ ⊗ 1 + 1 ⊗ E₂`. -/
theorem HasEnergies.tensor {N₁ : Submodule K V} {N₂ : Submodule K W} (h₁ : HasEnergies E₁ N₁) (h₂ : HasEnergies E₂ N₂) :
    HasEnergies (tensorSum E₁ E₂) (tmulSpan N₁ N₂) := by
  refine (tmulSpan_le_iSup h₁ h₂).trans (iSup_mono fun k => le_inf (iSup₂_le fun x _ => ?_)
    (iSup_le_eigenspace (fun _ => inf_le_right) (fun _ => inf_le_right) k))
  exact Cohomology.tmulSpan_mono inf_le_left inf_le_left

/-- **Vectors of the energy zero in a tensor product.** Let `N₁` and `N₂` be spanned by eigenvectors of `E₁` and `E₂`
with the eigenvalues `0, 1, 2, …`. A vector of `N₁ ⊗ N₂` that is annihilated by `E₁ ⊗ 1 + 1 ⊗ E₂` belongs to the tensor
product of the kernels of `E₁` on `N₁` and of `E₂` on `N₂`. -/
theorem HasEnergies.mem_tmulSpan_zero [CharZero K] {N₁ : Submodule K V} {N₂ : Submodule K W} (h₁ : HasEnergies E₁ N₁)
    (h₂ : HasEnergies E₂ N₂) {x : V ⊗[K] W} (hx : x ∈ tmulSpan N₁ N₂) (h0 : tensorSum E₁ E₂ x = 0) :
    x ∈ tmulSpan (N₁ ⊓ LinearMap.ker E₁) (N₂ ⊓ LinearMap.ker E₂) := by
  have h := mem_of_mem_iSup_of_le (P := fun k : ℕ => eigenspace (tensorSum E₁ E₂) (k : K))
    ((Module.End.eigenspaces_iSupIndep _).comp Nat.cast_injective)
    (iSup_le_eigenspace (fun _ => inf_le_right) fun _ => inf_le_right) (tmulSpan_le_iSup h₁ h₂ hx) (i := 0)
    (mem_eigenspace_iff.mpr (by rw [h0, Nat.cast_zero, zero_smul]))
  refine (iSup₂_le fun x hx => ?_ : _ ≤ tmulSpan (N₁ ⊓ LinearMap.ker E₁) (N₂ ⊓ LinearMap.ker E₂)) h
  obtain ⟨h3, h4⟩ := Nat.add_eq_zero_iff.mp hx
  rw [h3, h4, Nat.cast_zero, Module.End.eigenspace_zero, Module.End.eigenspace_zero]

/-- If the eigenvectors of `E₁` and of `E₂` with the eigenvalues `0, 1, 2, …` span the two factors, then the same holds
for `E₁ ⊗ 1 + 1 ⊗ E₂` on the tensor product. -/
theorem iSup_eigenspace_tensorSum (h₁ : ⨆ n : ℕ, eigenspace E₁ (n : K) = ⊤)
    (h₂ : ⨆ n : ℕ, eigenspace E₂ (n : K) = ⊤) : ⨆ n : ℕ, eigenspace (tensorSum E₁ E₂) (n : K) = ⊤ := by
  rw [eq_top_iff, ← Cohomology.tmulSpan_top K V W]
  exact (tmulSpan_le_iSup h₁.ge h₂.ge).trans
    (iSup_mono fun k => iSup_le_eigenspace (fun _ => le_rfl) (fun _ => le_rfl) k)

/-- For the operator zero the eigenvectors with the eigenvalues `0, 1, 2, …` span the space: all vectors have the
eigenvalue zero. -/
theorem iSup_eigenspace_zero : ⨆ n : ℕ, eigenspace (0 : Module.End K V) (n : K) = ⊤ :=
  eq_top_iff.mpr fun v _ => Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.mpr (by simp))

/-- The commutator of `E₁ ⊗ 1 + 1 ⊗ E₂` with a mode of a vector of the first factor, for an energy operator `E₁`. The
operator `E₂` is arbitrary. -/
theorem tensorSum_prod_inl [Algebra ℚ K] [VertexSuperAlgebra K V] [VertexSuperAlgebra K W] (h₁ : IsEnergy E₁) (n : ℤ)
    (a : V) (t : V ⊗[K] W) : tensorSum E₁ E₂ (prod (𝕜 := K) n (a ⊗ₜ vac (𝕜 := K)) t) =
      prod (𝕜 := K) n (E₁ a ⊗ₜ vac (𝕜 := K)) t + prod (𝕜 := K) n (a ⊗ₜ vac (𝕜 := K)) (tensorSum E₁ E₂ t) -
        ((2 * (n + 1) : ℤ) : K) • prod (𝕜 := K) n (a ⊗ₜ vac (𝕜 := K)) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | tmul v w =>
    simp only [tensorSum_tmul, map_add, CosetInvariants.tensor_prod_vac_right_tmul, h₁.map_prod,
      TensorProduct.add_tmul, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul']
    abel

/-- The operator `E₁ ⊗ 1` commutes with the modes of the homogeneous vectors of the second factor, if `E₁` preserves the
parity. -/
theorem tensorSum_zero_prod_inr [Algebra ℚ K] [VertexSuperAlgebra K V] [VertexSuperAlgebra K W]
    (h₁ : ∀ (q : Parity) (x : V), E₁ (proj (𝕜 := K) q x) = proj (𝕜 := K) q (E₁ x)) (n : ℤ) {q : Parity} {b : W}
    (hb : proj (𝕜 := K) q b = b) (t : V ⊗[K] W) :
    tensorSum E₁ (0 : Module.End K W) (prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) t) =
      prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) (tensorSum E₁ (0 : Module.End K W) t) := by
  have key : ∀ (r : Parity) (v : V) (w : W), proj (𝕜 := K) r v = v →
      tensorSum E₁ (0 : Module.End K W) (prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) (v ⊗ₜ w)) =
        prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) (tensorSum E₁ (0 : Module.End K W) (v ⊗ₜ w)) := fun r v w hv => by
    have hv' : proj (𝕜 := K) r (E₁ v) = E₁ v := by rw [← h₁, hv]
    rw [CosetInvariants.tensor_prod_vac_left_homog_tmul n hb hv, map_smul, tensorSum_tmul, tensorSum_tmul,
      LinearMap.zero_apply, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero, add_zero,
      CosetInvariants.tensor_prod_vac_left_homog_tmul n hb hv']
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w =>
    rw [← proj_add (𝕜 := K) v, TensorProduct.add_tmul]
    simp only [map_add, key _ _ w (proj_self (𝕜 := K) _ v)]

/-- **The tensor product of two energy operators** is an energy operator. -/
theorem IsEnergy.tensor [Algebra ℚ K] [VertexSuperAlgebra K V] [VertexSuperAlgebra K W] (h₁ : IsEnergy E₁)
    (h₂ : IsEnergy E₂) : IsEnergy (tensorSum E₁ E₂) where
  map_proj q x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w =>
      cases q
      · change tensorSum E₁ E₂ (tensorProj Parity.even (v ⊗ₜ w)) = tensorProj Parity.even _
        simp only [tensorProj_even_tmul, tensorSum_tmul, map_add, h₁.map_proj, h₂.map_proj]
        abel
      · change tensorSum E₁ E₂ (tensorProj Parity.odd (v ⊗ₜ w)) = tensorProj Parity.odd _
        simp only [tensorProj_odd_tmul, tensorSum_tmul, map_add, h₁.map_proj, h₂.map_proj]
        abel
  map_prod n x y := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]; abel
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [map_add, hy, hy', smul_add]; abel
      | tmul c d =>
        -- the statement for one term of the sum
        have key : ∀ r, tensorSum E₁ E₂ (tensorProdTerm n r a b c d) = tensorProdTerm n r (E₁ a) b c d +
            tensorProdTerm n r a (E₂ b) c d + (tensorProdTerm n r a b (E₁ c) d + tensorProdTerm n r a b c (E₂ d)) -
              ((2 * (n + 1) : ℤ) : K) • tensorProdTerm n r a b c d := fun r => by
          have h3 : ∀ q u, E₁ (prod (𝕜 := K) r a (proj (𝕜 := K) q u)) = prod (𝕜 := K) r (E₁ a) (proj (𝕜 := K) q u) +
              prod (𝕜 := K) r a (proj (𝕜 := K) q (E₁ u)) - ((2 * (r + 1) : ℤ) : K) • prod (𝕜 := K) r a
                (proj (𝕜 := K) q u) := fun q u => by rw [h₁.map_prod, h₁.map_proj]
          simp only [tensorProdTerm, map_add, tensorSum_tmul, h3, h₂.map_prod, map_sub, LinearMap.sub_apply,
            h₂.map_proj, TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub,
            TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
          push_cast
          module
        -- a common range of summation
        have hb : ∀ a b c d, ∃ N : ℕ, ∀ M : ℕ, N ≤ M → tensorProdPure (𝕜 := K) (V := V) (W := W) n a b c d =
            ∑ r ∈ Finset.Icc (-(M : ℤ)) M, tensorProdTerm n r a b c d := fun a b c d => by
          obtain ⟨A, B, hA, hB⟩ := tensorProdPure_exists_bounds (𝕜 := K) n a b c d
          exact ⟨A.natAbs + B.natAbs, fun M hM => tensorProdPure_eq_sum_Icc n a b c d
            (fun r hr => hA r (by omega)) fun r hr => hB r (by omega)⟩
        obtain ⟨N₀, h0⟩ := hb a b c d
        obtain ⟨N₁, h1⟩ := hb (E₁ a) b c d
        obtain ⟨N₂, h2⟩ := hb a (E₂ b) c d
        obtain ⟨N₃, h3⟩ := hb a b (E₁ c) d
        obtain ⟨N₄, h4⟩ := hb a b c (E₂ d)
        set M := N₀ + N₁ + N₂ + N₃ + N₄
        change tensorSum E₁ E₂ (tensorProdPure n a b c d) = prod (𝕜 := K) n (E₁ a ⊗ₜ b + a ⊗ₜ E₂ b) (c ⊗ₜ d) +
          prod (𝕜 := K) n (a ⊗ₜ b) (E₁ c ⊗ₜ d + c ⊗ₜ E₂ d) - _ • tensorProdPure n a b c d
        rw [map_add, LinearMap.add_apply, map_add]
        change _ = tensorProdPure n (E₁ a) b c d + tensorProdPure n a (E₂ b) c d +
          (tensorProdPure n a b (E₁ c) d + tensorProdPure n a b c (E₂ d)) - _
        rw [h0 M (by omega), h1 M (by omega), h2 M (by omega), h3 M (by omega), h4 M (by omega), map_sum,
          Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => key r
  top := iSup_eigenspace_tensorSum h₁.top h₂.top

end Tensor

end W1Infinity.BRST
