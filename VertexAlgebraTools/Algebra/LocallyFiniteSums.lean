module

public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Locally finite sums of operators

A sequence of operators on a module `M` is locally finite if every vector is annihilated by all but finitely many of
them (`IsLocallyFinite`). Then their sum is an operator (`locSum`). A sequence `X n`, `n ∈ ℤ`, of operators is smooth if
every vector is annihilated by `X n` for large `n` (`Smooth`). Examples are the modes of a field on a module of a vertex
algebra. For smooth sequences sums such as `∑_{m ≥ 0} c_m Y_m X_{m+1}` and `∑_{m ≥ 0} c_m X_{p-m} X_{q+m}` are locally
finite (`Smooth.isLocallyFinite_comp`, `Smooth.isLocallyFinite_quad`). The sums are linear (`locSum_add`,
`locSum_smul`), and the commutator with an operator is taken term by term (`locSum_lie`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Finset (range)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A sequence of operators of which only finitely many act nontrivially on a given vector. -/
def IsLocallyFinite (f : ℕ → Module.End R M) : Prop := ∀ v, ∃ N, ∀ n, N ≤ n → f n v = 0

/-- The sum of a locally finite sequence of operators. -/
def locSum (f : ℕ → Module.End R M) (h : IsLocallyFinite f) : Module.End R M where
  toFun v := finiteSum fun n => f n v
  map_add' v w := by
    simp only [map_add]
    exact finiteSum_add (h v) (h w)
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    exact finiteSum_smul c (h v)

/-- Evaluate a locally finite operator sum by summing the values on the given vector. -/
theorem locSum_apply (f : ℕ → Module.End R M) (h : IsLocallyFinite f) (v : M) :
    locSum f h v = finiteSum fun n => f n v := rfl

/-- Any cutoff beyond which the terms kill `v` computes the value of the sum on `v`. -/
theorem locSum_eq_sum (f : ℕ → Module.End R M) (h : IsLocallyFinite f) {v : M} {N : ℕ} (hN : ∀ n, N ≤ n → f n v = 0) :
    locSum f h v = ∑ n ∈ range N, f n v := finiteSum_eq_sum_range hN

/-- The modes with large index annihilate a given vector. -/
def Smooth (X : ℤ → Module.End R M) : Prop := ∀ v, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → X n v = 0

/-- A smooth right factor `X (m+1)` ensures local finiteness for arbitrary weights and left factors. -/
theorem Smooth.isLocallyFinite_comp {X : ℤ → Module.End R M} (h : Smooth X) (c : ℕ → R) (Y : ℕ → Module.End R M) :
    IsLocallyFinite fun m => c m • (Y m * X (m + 1)) := fun v => by
  obtain ⟨N, hN⟩ := h v
  refine ⟨N, fun n hn => ?_⟩
  rw [LinearMap.smul_apply, mul_apply_eq_comp, hN _ (by omega), map_zero, smul_zero]

/-- Finitely many smooth sequences have a common bound for the modes that do not annihilate a given vector. -/
theorem Smooth.exists_bound {U : ℕ → ℤ → Module.End R M} (h : ∀ s, Smooth (U s)) (k : ℕ) (v : M) :
    ∃ N : ℕ, ∀ s < k, ∀ n : ℤ, (N : ℤ) ≤ n → U s n v = 0 := by
  choose N hN using fun s => h s v
  refine ⟨(range k).sup N, fun s hs n hn => hN s n (le_trans ?_ hn)⟩
  exact_mod_cast Finset.le_sup (f := N) (Finset.mem_range.mpr hs)

/-- For a smooth sequence `J` the sum of the operators `c_m J_{p-m} J_{q+m}`, `m ≥ 0`, is locally finite. -/
theorem Smooth.isLocallyFinite_quad {J : ℤ → Module.End R M} (h : Smooth J) (c : ℕ → R) (p q : ℤ) :
    IsLocallyFinite fun m : ℕ => c m • (J (p - m) * J (q + m)) := fun v => by
  obtain ⟨N, hN⟩ := h v
  refine ⟨N + q.natAbs, fun n hn => ?_⟩
  beta_reduce
  rw [LinearMap.smul_apply, mul_apply_eq_comp, hN _ (by omega), map_zero, smul_zero]

/-- An extension of the base ring preserves smooth sequences. -/
theorem Smooth.baseChange (S : Type*) [CommRing S] [Algebra R S] {X : ℤ → Module.End R M} (h : Smooth X) :
    Smooth fun n => (X n).baseChange S := fun x => by
  induction x using TensorProduct.inductionOn with
  | tmul c v => exact (h v).imp fun N hN n hn => by rw [LinearMap.baseChange_tmul, hN n hn, TensorProduct.tmul_zero]
  | add x y hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    exact ⟨N₁ + N₂, fun n hn => by rw [map_add, h₁ n (by omega), h₂ n (by omega), add_zero]⟩

/-! ### Linearity, shift and commutators -/

section LocallyFinite

variable {f g : ℕ → Module.End R M}

/-- The larger of two cutoffs on a vector works for the termwise sum. -/
theorem IsLocallyFinite.add (hf : IsLocallyFinite f) (hg : IsLocallyFinite g) : IsLocallyFinite fun m => f m + g m :=
    fun v => by
  obtain ⟨N₁, h₁⟩ := hf v
  obtain ⟨N₂, h₂⟩ := hg v
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [LinearMap.add_apply, h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn), add_zero]

/-- Scalar multiplication preserves local finiteness of a sequence of operators. -/
theorem IsLocallyFinite.smul (c : R) (hf : IsLocallyFinite f) : IsLocallyFinite fun m => c • f m := fun v => by
  obtain ⟨N, h⟩ := hf v
  exact ⟨N, fun n hn => by rw [LinearMap.smul_apply, h n hn, smul_zero]⟩

/-- For a commutator with `X` it suffices to bound the original sequence on both `v` and `X v`. -/
theorem IsLocallyFinite.lie (hf : IsLocallyFinite f) (X : Module.End R M) : IsLocallyFinite fun m => ⁅f m, X⁆ :=
    fun v => by
  obtain ⟨N₁, h₁⟩ := hf v
  obtain ⟨N₂, h₂⟩ := hf (X v)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  beta_reduce
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn), map_zero, sub_zero]

/-- Dropping the first operator preserves local finiteness. -/
theorem IsLocallyFinite.tail (hf : IsLocallyFinite f) : IsLocallyFinite fun m => f (m + 1) := fun v => by
  obtain ⟨N, h⟩ := hf v
  exact ⟨N, fun n hn => h _ (by omega)⟩

/-- Termwise equal sequences define the same locally finite operator sum. -/
theorem locSum_congr (hf : IsLocallyFinite f) (hg : IsLocallyFinite g) (h : ∀ m, f m = g m) :
    locSum f hf = locSum g hg := by
  obtain rfl : f = g := funext h
  rfl

/-- The locally finite sum of a termwise sum is the sum of the two operators. -/
theorem locSum_add (hf : IsLocallyFinite f) (hg : IsLocallyFinite g) :
    locSum (fun m => f m + g m) (hf.add hg) = locSum f hf + locSum g hg := by
  ext v
  rw [LinearMap.add_apply, locSum_apply, locSum_apply, locSum_apply]
  exact finiteSum_add (hf v) (hg v)

/-- A constant scalar can be taken outside a locally finite operator sum. -/
theorem locSum_smul (c : R) (hf : IsLocallyFinite f) :
    locSum (fun m => c • f m) (hf.smul c) = c • locSum f hf := by
  ext v
  rw [LinearMap.smul_apply, locSum_apply, locSum_apply]
  exact finiteSum_smul c (hf v)

/-- The commutator with a locally finite sum is taken term by term. -/
theorem locSum_lie (hf : IsLocallyFinite f) (X : Module.End R M) :
    ⁅locSum f hf, X⁆ = locSum (fun m => ⁅f m, X⁆) (hf.lie X) := by
  ext v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, locSum_apply, locSum_apply,
    locSum_apply, map_finiteSum X (hf v)]
  refine (finiteSum_sub (hf (X v)) ?_).symm
  obtain ⟨N, h⟩ := hf v
  exact ⟨N, fun n hn => by rw [h n hn, map_zero]⟩

/-- Splitting off the first term. -/
theorem locSum_succ (hf : IsLocallyFinite f) : locSum f hf = f 0 + locSum (fun m => f (m + 1)) hf.tail := by
  ext v
  obtain ⟨N, h⟩ := hf v
  rw [LinearMap.add_apply, locSum_eq_sum f hf (N := N + 1) fun n hn => h n (by omega),
    locSum_eq_sum _ hf.tail (N := N) fun n hn => h (n + 1) (by omega), Finset.sum_range_succ', add_comm]

/-- A sum with one nonzero term. -/
theorem locSum_eq_single (hf : IsLocallyFinite f) (k : ℕ) (h : ∀ m, m ≠ k → f m = 0) : locSum f hf = f k := by
  ext v
  rw [locSum_apply]
  exact finiteSum_eq_single k fun m hm => by rw [h m hm, LinearMap.zero_apply]

/-- A locally finite sum vanishes when every operator in the sequence vanishes. -/
theorem locSum_eq_zero (hf : IsLocallyFinite f) (h : ∀ m, f m = 0) : locSum f hf = 0 := by
  ext v
  rw [locSum_apply]
  exact finiteSum_eq_zero fun m => by rw [h m, LinearMap.zero_apply]

end LocallyFinite

end VertexAlgebraTools
