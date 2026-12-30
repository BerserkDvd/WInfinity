module

public import VertexAlgebraTools.LeadingTerms.SymbolAlgebra

import VertexAlgebraTools.Algebra.LocallyFiniteOperators
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel

/-!
# Projections and homotopies in the algebra of symbols

This file is about linear maps of the span of the generators, which are called letters here, and about their extensions
to the algebra of symbols (`SymbolAlgebra`).

*Projections.* Let `n` be an even linear map of the span of the letters with `n² = n` (`IsLetterProj`). So every letter
is the sum of a vector with `n = 1` and of a vector with `n = 0`. The map `n` extends to a derivation of the algebra of
symbols, and `1 - n` extends to a homomorphism `pr`, which sets the letters with `n = 1` equal to zero.

* `IsLetterProj.letterDer_eq_zero_iff`: the derivation vanishes on `x` if and only if `pr x = x`. This means that `x` is
  a polynomial in the linear combinations of letters with `n = 0`.

*Homotopies.* Let `d` and `k` be odd linear maps of the span of the letters such that `d² = 0` and such that
`n = dk + kd` is idempotent (`LetterHomotopy`). They extend to odd derivations `diff` and `htpy` of the algebra of
symbols. Let `count` be the derivation that extends `n`.

* `LetterHomotopy.diff_htpy_add`: `diff ∘ htpy + htpy ∘ diff = count`, and `LetterHomotopy.diff_diff`: `diff² = 0`.
* `LetterHomotopy.exists_eq_pr_add`: a closed vector `x` is equal to `pr x + diff (htpy u)` for a vector `u`. So the
  cohomology of `diff` is represented by polynomials in the letters with `n = 0`.

*Proofs.* The algebra of symbols is spanned by the words in vectors with `n = 1` and vectors with `n = 0`. Such a word
is an eigenvector of the derivation that extends `n`, and the eigenvalue is the number of the letters with `n = 1`. The
homomorphism `pr` is the projection to the eigenspace with the eigenvalue zero. The formula for the anticommutator holds
on the letters, and both sides are derivations. So `diff` commutes with `count`. For a closed vector `x` the components
`xᵢ` in the eigenspaces are therefore closed, and for `i ≥ 1` one has `i xᵢ = count xᵢ = diff (htpy xᵢ)`.

*Source.* The result is `H(S(V), d) = S(H(V, d))`, see Lemma 4.4 of De Sole and Kac, arXiv:math-ph/0511055.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

namespace LinearOPE

variable {K G : Type*} [Field K]

/-! ### Projections of the letters -/

/-- The linear map `1 - n` of the span of the letters. A linear map is given by the images of the generators. -/
def letterCompl (n : G → G →₀ K) (a : G) : G →₀ K := Finsupp.single a 1 - n a

/-- The complement of the complement is the map itself. -/
theorem letterCompl_letterCompl (n : G → G →₀ K) : letterCompl (letterCompl n) = n :=
  funext fun _ => sub_sub_cancel _ _

/-- The map `1 - n`, applied to a linear combination of letters. -/
private theorem linComb_letterCompl (n : G → G →₀ K) (l : G →₀ K) :
    Finsupp.linearCombination K (letterCompl n) l = l - Finsupp.linearCombination K n l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [letterCompl, smul_sub, Finsupp.sum_sub, Finsupp.smul_single_one, Finsupp.sum_single]

/-- **A projection of the letters**: an even linear map `n` of the span of the letters with `n² = n`. So every letter is
the sum of a vector with `n = 1` and of a vector with `n = 0`. -/
structure IsLetterProj (par : G → Parity) (n : G → G →₀ K) : Prop where
  /-- The map is even. -/
  par_eq : ∀ a, ∀ c ∈ (n a).support, par c = par a
  /-- The map is a projection. -/
  idem : ∀ a, Finsupp.linearCombination K n (n a) = n a

namespace IsLetterProj

variable {par : G → Parity} {n : G → G →₀ K} (h : IsLetterProj par n)
include h

/-- The map `1 - n` is a projection, too. -/
theorem compl : IsLetterProj par (letterCompl n) where
  par_eq a c hc := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_sub hc) with hc | hc
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]
    · exact h.par_eq a c hc
  idem a := by
    rw [linComb_letterCompl, letterCompl, map_sub, Finsupp.linearCombination_single, one_smul, h.idem, sub_self,
      sub_zero]

/-- The map is even, in the form that is needed for the derivation that extends it. -/
theorem par_add_even (a : G) : ∀ c ∈ (n a).support, par c = par a + Parity.even := fun c hc => by
  rw [h.par_eq a c hc, Parity.add_even]

variable [Algebra ℚ K]

/-- **The homomorphism that extends** `1 - n`: it sets the letters with `n = 1` equal to zero. -/
def pr : VertexAlgHom K (SymbolAlgebra K par) (SymbolAlgebra K par) := letterHom (letterCompl n) h.compl.par_eq

/-- The element of the algebra of symbols that belongs to a linear combination of letters. -/
local notation "lc" => Finsupp.linearCombination K (Voa.gen (commOPE K par))

/-- The value of `pr` on a generator. -/
theorem pr_gen (a : G) : h.pr (Voa.gen _ a) = lc (letterCompl n a) := letterHom_gen _ a

/-- The homomorphism `pr` on the modes of the generators. -/
theorem pr_op (a : G) (m : ℤ) (v : SymbolAlgebra K par) :
    h.pr (Voa.op _ a m v) = prod (𝕜 := K) m (lc (letterCompl n a)) (h.pr v) := letterHom_op _ a m v

/-- The derivation of the algebra of symbols that extends `n`. -/
local notation "N" => letterDer par Parity.even n

/-- A mode of a vector of letters with `n = c` raises the eigenvalue of the derivation by `c`. -/
private theorem der_linComb {a : G} {l : G →₀ K} (hl : ∀ c ∈ l.support, par c = par a) {c : K}
    (hc : Finsupp.linearCombination K n l = c • l) (m : ℤ) {v : SymbolAlgebra K par} {e : K} (hv : N v = e • v) :
    N (prod (𝕜 := K) m (lc l) v) = (c + e) • prod (𝕜 := K) m (lc l) v := by
  rw [(isDerivation_letterDer h.par_add_even).linComb hl, letterDer_linComb h.par_add_even, hc, map_smul, map_smul,
    LinearMap.smul_apply, Parity.koszulSign_even_left, one_smul, hv, map_smul, ← add_smul]

omit h in
/-- A letter is the sum of a vector with `n = 0` and of a vector with `n = 1`. -/
private theorem op_eq (n : G → G →₀ K) (a : G) (m : ℤ) (v : SymbolAlgebra K par) : Voa.op (commOPE K par) a m v =
    prod (𝕜 := K) m (lc (letterCompl n a)) v + prod (𝕜 := K) m (lc (n a)) v := by
  rw [letterCompl, map_sub, map_sub, LinearMap.sub_apply, sub_add_cancel, Finsupp.linearCombination_single, one_smul,
    Voa.prod_gen]

private theorem der_compl (a : G) (m : ℤ) {v : SymbolAlgebra K par} {e : K} (hv : N v = e • v) :
    N (prod (𝕜 := K) m (lc (letterCompl n a)) v) = e • prod (𝕜 := K) m (lc (letterCompl n a)) v := by
  have h1 : Finsupp.linearCombination K n (letterCompl n a) = (0 : K) • letterCompl n a := by
    rw [letterCompl, map_sub, Finsupp.linearCombination_single, one_smul, h.idem, sub_self, zero_smul]
  have h2 := h.der_linComb (h.compl.par_eq a) h1 m hv
  rwa [zero_add] at h2

private theorem der_self (a : G) (m : ℤ) {v : SymbolAlgebra K par} {e : K} (hv : N v = e • v) :
    N (prod (𝕜 := K) m (lc (n a)) v) = (1 + e) • prod (𝕜 := K) m (lc (n a)) v :=
  h.der_linComb (h.par_eq a) ((h.idem a).trans (one_smul _ _).symm) m hv

omit h in
variable (par n) in
/-- The sum of the eigenspaces of the derivation with the eigenvalues `1, 2, …`. -/
private def positive : Submodule K (SymbolAlgebra K par) := ⨆ i : ℕ, Module.End.eigenspace N ((i + 1 : ℕ) : K)

/-- The sum of the eigenspaces with the eigenvalues `1, 2, …` is stable under the modes. -/
private theorem op_mem_positive (a : G) (m : ℤ) {v : SymbolAlgebra K par} (hv : v ∈ positive par n) :
    Voa.op _ a m v ∈ positive par n := by
  refine (iSup_le fun i => ?_ : positive par n ≤ (positive par n).comap (Voa.op (commOPE K par) a m)) hv
  intro v hv
  have hv := Module.End.mem_eigenspace_iff.mp hv
  rw [Submodule.mem_comap, op_eq n]
  refine add_mem (Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.mpr (h.der_compl a m hv)))
    (Submodule.mem_iSup_of_mem (i + 1) (Module.End.mem_eigenspace_iff.mpr ?_))
  rw [h.der_self a m hv, add_comm, Nat.cast_succ (i + 1)]

/-- The vector `pr v` belongs to the eigenspace of the derivation with the eigenvalue zero, and `v - pr v` is a sum of
eigenvectors with the eigenvalues `1, 2, …`. -/
private theorem pr_spec (v : SymbolAlgebra K par) : N (h.pr v) = 0 ∧ v - h.pr v ∈ positive par n := by
  have hS : LinearMap.ker (N ∘ₗ h.pr.toLinearMap) ⊓ (positive par n).comap (LinearMap.id - h.pr.toLinearMap) = ⊤ := by
    refine Voa.eq_top_of_mem _ ⟨?_, ?_⟩ fun a m v hv => ?_
    · change N (h.pr (VertexSuperAlgebra.vac (𝕜 := K))) = 0
      rw [VertexAlgHom.map_vac]
      exact (isDerivation_letterDer h.par_add_even).vac
    · change VertexSuperAlgebra.vac (𝕜 := K) - h.pr (VertexSuperAlgebra.vac (𝕜 := K)) ∈ positive par n
      rw [VertexAlgHom.map_vac, sub_self]
      exact zero_mem _
    · obtain ⟨h1, h2⟩ := hv
      change N (h.pr v) = 0 at h1
      change v - h.pr v ∈ positive par n at h2
      have h3 : N (h.pr v) = (0 : K) • h.pr v := by rw [h1, zero_smul]
      refine ⟨?_, ?_⟩
      · change N (h.pr (Voa.op _ a m v)) = 0
        rw [pr_op, h.der_compl a m h3, zero_smul]
      · change Voa.op _ a m v - h.pr (Voa.op _ a m v) ∈ positive par n
        have e1 : Voa.op _ a m v - h.pr (Voa.op _ a m v) = Voa.op _ a m (v - h.pr v) +
            prod (𝕜 := K) m (lc (n a)) (h.pr v) := by
          rw [pr_op, map_sub, op_eq n a m (h.pr v)]; abel
        rw [e1]
        refine add_mem (h.op_mem_positive a m h2) (Submodule.mem_iSup_of_mem 0 (Module.End.mem_eigenspace_iff.mpr ?_))
        rw [h.der_self a m h3, add_zero, Nat.zero_add, Nat.cast_one]
  exact (hS ▸ Submodule.mem_top : v ∈ _ ⊓ _)

omit h in
/-- The zero vector is the only common element of the eigenspace zero and of the sum of the others. -/
private theorem eq_zero_of_mem_positive {v : SymbolAlgebra K par} (h0 : N v = 0) (h1 : v ∈ positive par n) :
    v = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h2 := (Module.End.eigenspaces_iSupIndep N).comp (Nat.cast_injective (R := K)) 0
  refine (Submodule.mem_bot K).mp (h2.le_bot ⟨?_, ?_⟩)
  · refine Module.End.mem_eigenspace_iff.mpr ?_
    rw [h0, Nat.cast_zero, zero_smul]
  · refine (iSup_le fun i => ?_ : positive par n ≤ _) h1
    exact le_iSup₂_of_le (i + 1) (Nat.succ_ne_zero i) le_rfl

/-- **The derivation that extends `n` vanishes on `x` if and only if `x` is a polynomial in the letters with `n = 0`**,
that is, if `pr x = x`. -/
theorem letterDer_eq_zero_iff {x : SymbolAlgebra K par} : N x = 0 ↔ h.pr x = x := by
  obtain ⟨h1, h2⟩ := h.pr_spec x
  refine ⟨fun h0 => ?_, fun h0 => h0 ▸ h1⟩
  exact (sub_eq_zero.mp (eq_zero_of_mem_positive (by rw [map_sub, h0, h1, sub_zero]) h2)).symm

end IsLetterProj

/-! ### Homotopies on the letters -/

/-- The anticommutator `dk + kd` of two linear maps of the letters, which are given by the images of the generators. -/
def letterAnticomm (d k : G → G →₀ K) (a : G) : G →₀ K :=
  Finsupp.linearCombination K d (k a) + Finsupp.linearCombination K k (d a)

/-- The anticommutator is idempotent, if `d² = 0`, `k² = 0`, `dkd = d` and `kdk = k`. -/
theorem letterAnticomm_idem {d k : G → G →₀ K} (hdd : ∀ a, Finsupp.linearCombination K d (d a) = 0)
    (hkk : ∀ a, Finsupp.linearCombination K k (k a) = 0)
    (hdkd : ∀ a, Finsupp.linearCombination K d (Finsupp.linearCombination K k (d a)) = d a)
    (hkdk : ∀ a, Finsupp.linearCombination K k (Finsupp.linearCombination K d (k a)) = k a) (a : G) :
    Finsupp.linearCombination K (letterAnticomm d k) (letterAnticomm d k a) = letterAnticomm d k a := by
  have hdd' : ∀ l, Finsupp.linearCombination K d (Finsupp.linearCombination K d l) = 0 := fun l => by
    rw [map_linComb]; exact linComb_eq_zero hdd l
  have hkk' : ∀ l, Finsupp.linearCombination K k (Finsupp.linearCombination K k l) = 0 := fun l => by
    rw [map_linComb]; exact linComb_eq_zero hkk l
  have h : ∀ l, Finsupp.linearCombination K (letterAnticomm d k) l =
      Finsupp.linearCombination K d (Finsupp.linearCombination K k l) +
        Finsupp.linearCombination K k (Finsupp.linearCombination K d l) := fun l => by
    rw [map_linComb, map_linComb, ← linComb_add]; rfl
  rw [h, letterAnticomm, map_add, map_add, map_add, map_add, hkdk, hdkd, hdd', hkk', map_zero, map_zero, add_zero,
    zero_add]

/-- **A differential on the letters and a homotopy.** The two linear maps `d` and `k` of the span of the generators are
odd and preserve the rank `ρ`, `d² = 0`, and `n = dk + kd` is idempotent. So every letter is the sum of a vector with
`n = 1` and of a vector with `n = 0`. -/
structure LetterHomotopy (K : Type*) [Field K] (par : G → Parity) (ρ : G → ℕ) where
  /-- The images of the generators under the differential. -/
  d : G → G →₀ K
  /-- The images of the generators under the homotopy. -/
  k : G → G →₀ K
  /-- The differential is odd and preserves the rank. -/
  d_mem : ∀ a, ∀ c ∈ (d a).support, par c = par a + Parity.odd ∧ ρ c = ρ a
  /-- The homotopy is odd and preserves the rank. -/
  k_mem : ∀ a, ∀ c ∈ (k a).support, par c = par a + Parity.odd ∧ ρ c = ρ a
  /-- The square of the differential is zero. -/
  d_d : ∀ a, Finsupp.linearCombination K d (d a) = 0
  /-- The anticommutator is idempotent. -/
  idem : ∀ a, Finsupp.linearCombination K (letterAnticomm d k) (letterAnticomm d k a) = letterAnticomm d k a

/-- The letters in the image of a linear combination of letters under a linear map. -/
theorem exists_of_mem_support_linComb {R G' : Type*} [CommRing R] {A : G → G' →₀ R} {l : G →₀ R} {c : G'}
    (hc : c ∈ (Finsupp.linearCombination R A l).support) : ∃ b ∈ l.support, c ∈ (A b).support := by
  classical
  rw [Finsupp.linearCombination_apply] at hc
  obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hc)
  exact ⟨b, hb, Finsupp.support_smul h⟩

namespace LetterHomotopy

variable {par : G → Parity} {ρ : G → ℕ} (H : LetterHomotopy K par ρ)

/-- The anticommutator `n = dk + kd`. -/
def n (a : G) : G →₀ K := letterAnticomm H.d H.k a

/-- The anticommutator is even and preserves the rank. -/
theorem n_mem (a : G) : ∀ c ∈ (H.n a).support, par c = par a ∧ ρ c = ρ a := by
  classical
  have hp : ∀ p : Parity, p + Parity.odd + Parity.odd = p := fun p => by cases p <;> rfl
  intro c hc
  rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
  · obtain ⟨b, hb, hc⟩ := exists_of_mem_support_linComb h
    have h1 := H.k_mem a b hb
    have h2 := H.d_mem b c hc
    exact ⟨by rw [h2.1, h1.1, hp], h2.2.trans h1.2⟩
  · obtain ⟨b, hb, hc⟩ := exists_of_mem_support_linComb h
    have h1 := H.d_mem a b hb
    have h2 := H.k_mem b c hc
    exact ⟨by rw [h2.1, h1.1, hp], h2.2.trans h1.2⟩

/-- The anticommutator is a projection of the letters. -/
theorem isLetterProj : IsLetterProj par H.n := ⟨fun a c hc => (H.n_mem a c hc).1, H.idem⟩

private theorem hd (a : G) : ∀ c ∈ (H.d a).support, par c = par a + Parity.odd := fun c hc => (H.d_mem a c hc).1

private theorem hk (a : G) : ∀ c ∈ (H.k a).support, par c = par a + Parity.odd := fun c hc => (H.k_mem a c hc).1

variable [Algebra ℚ K]

/-- The differential of the algebra of symbols. -/
def diff : Module.End K (SymbolAlgebra K par) := letterDer par Parity.odd H.d

/-- The homotopy of the algebra of symbols. -/
def htpy : Module.End K (SymbolAlgebra K par) := letterDer par Parity.odd H.k

/-- The derivation of the algebra of symbols that extends `n`. Its eigenvalues are `0, 1, 2, …`. On the monomials it
counts the letters with `n = 1`. -/
def count : Module.End K (SymbolAlgebra K par) := letterDer par Parity.even H.n

/-- The homomorphism of the algebra of symbols that extends the projection `1 - n`: it sets the letters with `n = 1`
equal to zero. -/
def pr : VertexAlgHom K (SymbolAlgebra K par) (SymbolAlgebra K par) := H.isLetterProj.pr

/-- The element of the algebra of symbols that belongs to a linear combination of letters. -/
local notation "lc" => Finsupp.linearCombination K (Voa.gen (commOPE K par))

/-- The value of `pr` on a generator. -/
theorem pr_gen (a : G) : H.pr (Voa.gen _ a) = lc (Finsupp.single a 1 - H.n a) := H.isLetterProj.pr_gen a

/-- A polynomial `x` in the letters is annihilated by `count` if and only if it is a polynomial in the letters with
`n = 0`, that is `pr x = x`. -/
theorem count_eq_zero_iff {x : SymbolAlgebra K par} : H.count x = 0 ↔ H.pr x = x := H.isLetterProj.letterDer_eq_zero_iff

/-! ### The commutation relations -/

private theorem diff_op (a : G) (m : ℤ) (v : SymbolAlgebra K par) : H.diff (Voa.op _ a m v) =
    prod (𝕜 := K) m (lc (H.d a)) v + Parity.koszulSign K Parity.odd (par a) • Voa.op _ a m (H.diff v) := by
  rw [diff, letterDer_op H.hd]

private theorem htpy_op (a : G) (m : ℤ) (v : SymbolAlgebra K par) : H.htpy (Voa.op _ a m v) =
    prod (𝕜 := K) m (lc (H.k a)) v + Parity.koszulSign K Parity.odd (par a) • Voa.op _ a m (H.htpy v) := by
  rw [htpy, letterDer_op H.hk]

private theorem count_op (a : G) (m : ℤ) (v : SymbolAlgebra K par) :
    H.count (Voa.op _ a m v) = prod (𝕜 := K) m (lc (H.n a)) v + Voa.op _ a m (H.count v) := by
  rw [count, letterDer_op H.isLetterProj.par_add_even, Parity.koszulSign_even_left, one_smul]

/-- An odd derivation, applied to a mode of a linear combination of letters of the parity `|a| + 1`. -/
private theorem odd_linComb {A : G → G →₀ K} (hA : ∀ a, ∀ c ∈ (A a).support, par c = par a + Parity.odd) {a : G}
    {l : G →₀ K} (hl : ∀ c ∈ l.support, par c = par a + Parity.odd) (m : ℤ) (v : SymbolAlgebra K par) :
    letterDer par Parity.odd A (prod (𝕜 := K) m (lc l) v) = prod (𝕜 := K) m (lc (Finsupp.linearCombination K A l)) v -
      Parity.koszulSign K Parity.odd (par a) • prod (𝕜 := K) m (lc l) (letterDer par Parity.odd A v) := by
  rw [(isDerivation_letterDer hA).linComb hl, letterDer_linComb hA, Parity.koszulSign_add_right,
    Parity.koszulSign_odd_odd, mul_neg_one, neg_smul, ← sub_eq_add_neg]

/-- The square of the differential is zero. -/
theorem diff_diff (x : SymbolAlgebra K par) : H.diff (H.diff x) = 0 := by
  have hS : LinearMap.ker (H.diff ∘ₗ H.diff) = ⊤ := Voa.eq_top_of_mem _ (by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, diff, (isDerivation_letterDer H.hd).vac, map_zero]) fun a m v hv => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
    have h := odd_linComb H.hd (H.hd a) m v
    rw [H.d_d, map_zero, map_zero, LinearMap.zero_apply, zero_sub] at h
    rw [diff_op, map_add, map_smul, diff_op, hv, map_zero, smul_zero, add_zero]
    exact (congrArg (· + _) h).trans (neg_add_cancel _)
  exact LinearMap.mem_ker.mp (hS ▸ Submodule.mem_top : x ∈ LinearMap.ker (H.diff ∘ₗ H.diff))

/-- The anticommutator of the differential and the homotopy. -/
theorem diff_htpy_add (x : SymbolAlgebra K par) : H.diff (H.htpy x) + H.htpy (H.diff x) = H.count x := by
  refine Voa.linearMap_ext (f := H.diff ∘ₗ H.htpy + H.htpy ∘ₗ H.diff) (g := H.count) ?_ (fun a m v _ hv => ?_) x
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, diff, htpy, count,
      (isDerivation_letterDer H.hd).vac, (isDerivation_letterDer H.hk).vac,
      (isDerivation_letterDer H.isLetterProj.par_add_even).vac, map_zero, map_zero, add_zero]
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply] at hv ⊢
    have h1 : H.diff (prod (𝕜 := K) m (lc (H.k a)) v) = _ := odd_linComb H.hd (H.hk a) m v
    have h2 : H.htpy (prod (𝕜 := K) m (lc (H.d a)) v) = _ := odd_linComb H.hk (H.hd a) m v
    have h3 : Parity.koszulSign K Parity.odd (par a) * Parity.koszulSign K Parity.odd (par a) = 1 :=
      Parity.koszulSign_mul_self _ _ _
    rw [diff_op, htpy_op, map_add, map_add, map_smul, map_smul, diff_op, htpy_op, h1, h2, count_op, ← hv, map_add, n,
      letterAnticomm, map_add, map_add, LinearMap.add_apply, smul_add, smul_add, smul_smul, smul_smul, h3, one_smul,
      one_smul]
    change _ + (_ + _) + (_ + (_ + _)) = _
    simp only [diff, htpy]
    abel

/-- The differential commutes with `count`. -/
private theorem diff_count (x : SymbolAlgebra K par) : H.diff (H.count x) = H.count (H.diff x) := by
  rw [← diff_htpy_add, ← diff_htpy_add, map_add, diff_diff, diff_diff, map_zero, zero_add, add_zero]

/-! ### The homotopy -/

/-- **The homotopy.** Let `x` be a closed vector, or more generally a vector for which `diff x` is a polynomial in the
letters with `n = 0`. Then `x = pr x + diff (htpy u)` for a vector `u`. This vector can be chosen in every subspace that
contains `x` and is stable under `count`. -/
theorem exists_eq_pr_add {P : Submodule K (SymbolAlgebra K par)} (hP : ∀ x ∈ P, H.count x ∈ P) {x : SymbolAlgebra K par}
    (hx : x ∈ P) (h0 : H.count (H.diff x) = 0) : ∃ u ∈ P, x = H.pr x + H.diff (H.htpy u) := by
  have : CharZero K := algebraRat.charZero K
  let P' : Submodule K (SymbolAlgebra K par) := P ⊓ LinearMap.ker (H.count ∘ₗ H.diff)
  have hP' : ∀ y ∈ P', H.count y ∈ P' := fun y hy => ⟨hP y hy.1, by
    have h1 : H.count (H.diff y) = 0 := hy.2
    change H.count (H.diff (H.count y)) = 0
    rw [diff_count, h1, map_zero]⟩
  have hspec : ∀ v, H.count (H.pr v) = 0 ∧ v - H.pr v ∈ IsLetterProj.positive par H.n := H.isLetterProj.pr_spec
  -- the space is the sum of the eigenspaces of `count`
  have htop : ⨆ i : ℕ, Module.End.eigenspace H.count (i : K) = ⊤ := eq_top_iff.mpr fun v _ => by
    obtain ⟨h1, h2⟩ := hspec v
    rw [← add_sub_cancel (H.pr v) v]
    refine add_mem (Submodule.mem_iSup_of_mem 0 ?_) ((iSup_le fun i => ?_ : IsLetterProj.positive par H.n ≤ _) h2)
    · rw [Module.End.mem_eigenspace_iff, h1, Nat.cast_zero, zero_smul]
    · exact le_iSup (fun i : ℕ => Module.End.eigenspace H.count (i : K)) (i + 1)
  have h1 : P' ≤ ⨆ i : ℕ, P' ⊓ Module.End.eigenspace H.count (i : K) :=
    VertexAlgebraTools.le_iSup_inf (D := fun _ : Unit => H.count) (μ := fun (i : ℕ) _ => (i : K))
      (S := fun i => Module.End.eigenspace H.count (i : K)) (fun i j h => Nat.cast_injective (congrFun h ()))
      (fun i x hx _ => Module.End.mem_eigenspace_iff.mp hx) htop fun _ => hP'
  -- it is enough to consider eigenvectors
  have h2 : P' ≤ (P.map (H.diff ∘ₗ H.htpy)).comap (LinearMap.id - H.pr.toLinearMap) := by
    refine h1.trans (iSup_le fun i y hy => ?_)
    obtain ⟨⟨hyP, hy0⟩, hy⟩ := hy
    have hy0 : H.count (H.diff y) = 0 := hy0
    have hy := Module.End.mem_eigenspace_iff.mp hy
    change y - H.pr y ∈ P.map (H.diff ∘ₗ H.htpy)
    rcases i with _ | i
    · rw [Nat.cast_zero, zero_smul, count_eq_zero_iff] at hy
      rw [hy, sub_self]
      exact zero_mem _
    · have hi : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      have hd : H.diff y = 0 := by
        rw [← diff_count, hy, map_smul] at hy0
        exact (smul_eq_zero.mp hy0).resolve_left hi
      have hp : H.pr y = 0 := IsLetterProj.eq_zero_of_mem_positive (hspec y).1 (by
        have h3 : y ∈ IsLetterProj.positive par H.n :=
          Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.mpr hy)
        rw [← sub_sub_cancel y (H.pr y)]
        exact sub_mem h3 (hspec y).2)
      refine ⟨((i + 1 : ℕ) : K)⁻¹ • y, P.smul_mem _ hyP, ?_⟩
      have h4 := H.diff_htpy_add y
      rw [hd, map_zero, add_zero, hy] at h4
      rw [LinearMap.comp_apply, map_smul, map_smul, h4, smul_smul, inv_mul_cancel₀ hi, one_smul, hp, sub_zero]
  obtain ⟨u, hu, e⟩ := h2 ⟨hx, h0⟩
  refine ⟨u, hu, ?_⟩
  rw [show H.diff (H.htpy u) = x - H.pr x from e, add_sub_cancel]

end LetterHomotopy

end LinearOPE

end VertexAlgebraTools
