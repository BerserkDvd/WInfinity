module

public import W1Infinity.VertexAlgebra.Module
public import W1Infinity.VertexAlgebra.Tensor
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tensor products of modules

Let `M` be a module over the vertex algebra `V` and `N` a module over `W`. Then `M ⊗ N` is a module over `V ⊗ W`, with
the action `(a ⊗ b)₍ₙ₎(m ⊗ x) = ∑ᵢ a₍ᵢ₎m ⊗ b₍ₙ₋ᵢ₋₁₎x` (`VertexModule.tensor`, `VertexModule.tensor_act_tmul`). The
operators of `a ⊗ 1` and `1 ⊗ b` are those of the factors (`VertexModule.tensor_act_left`,
`VertexModule.tensor_act_right`), and the tensor product of the adjoint modules is the adjoint module
(`VertexModule.tensor_adjoint_act`).

The vertex algebra `V ⊗ W` was constructed from locality, the vacuum and the translation operator. A module has no
vacuum, so here the Borcherds identity is proved directly. For `a, c ∈ V` and `m ∈ M` consider the families of vectors

    F(q,p) = a₍ₚ₎(c₍q₎m),   G(p,q) = c₍q₎(a₍ₚ₎m),   H(k,q) = (a₍ₖ₎c)₍q₎m.

They are the coefficients of three series, in the variables `z, w` for `F` and `G`, and in `z - w, w` for `H`. The
Borcherds identity is a linear relation between them (`ModeFamily.Borcherds`). For pure tensors the three series of
`M ⊗ N` are the products of the series `F, G, H` for `a, c, m` with the series `F', G', H'` for `b, d, x`
(`ModeFamily.conv`).

Let `b₍ₖ₎d = 0` for `k ≥ K`. Then `(z-w)ᴷF' = (z-w)ᴷG'`, the coefficients `g(q,p)` of this series vanish for large `q`
and for large `p`, and they determine `H'` (`ModeFamily.Borcherds.residue`). It follows that the identity with the
indices `(m, n, k)` for the products is the sum over `p, q` of the identities with the indices `(m-1-p, n-1-q, k-K)`
for `F, G, H`, tensored with `g(q,p)` (`ModeFamily.borcherds_conv`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

namespace ModeFamily

/-! ### Finite sums -/

section Sums

variable {G : Type*} [AddCommMonoid G]

/-- `finiteSum` is the sum `∑ᶠ` of Mathlib. -/
theorem finiteSum_eq_finsum (f : ℕ → G) : finiteSum f = ∑ᶠ j, f j := by
  by_cases h : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0
  · obtain ⟨N, hN⟩ := h
    rw [finiteSum_eq_sum_range hN, finsum_eq_finsetSum_of_support_subset]
    intro j hj
    rw [Finset.coe_range, Set.mem_Iio]
    exact not_le.mp fun hc => hj (hN j hc)
  · rw [finsum_of_not_hasFiniteSupport]
    · simp only [finiteSum, h, ↓reduceDIte]
    · intro hf
      obtain ⟨N, hN⟩ := hf.bddAbove
      exact h ⟨N + 1, fun j hj => by_contra fun hc => absurd (hN hc) (by omega)⟩

/-- Two sums with finite joint support may be exchanged. -/
theorem finsum_exchange {α β : Type*} {f : α → β → G}
    (h : (fun x : α × β => f x.1 x.2).HasFiniteSupport) : ∑ᶠ a, ∑ᶠ b, f a b = ∑ᶠ b, ∑ᶠ a, f a b := by
  rw [← finsum_curry (fun x : α × β => f x.1 x.2) h,
    ← finsum_curry (fun x : β × α => f x.2 x.1) (h.fun_comp_of_injective Prod.swap_injective),
    ← finsum_comp_equiv (Equiv.prodComm β α)]
  rfl

/-- A sum may be computed along an injective map whose range contains the support. -/
theorem finsum_injective {α β : Type*} {f : β → G} {i : α → β} (hi : Function.Injective i)
    (h : ∀ b, b ∉ Set.range i → f b = 0) : ∑ᶠ a, f (i a) = ∑ᶠ b, f b := by
  rw [← finsum_mem_range hi, finsum_mem_def, Set.indicator_eq_self.mpr]
  exact fun b hb => by_contra fun hc => hb (h b hc)

/-- A finite sum over the integers is the sum over `p ≥ 0` plus the sum over `p < 0`. -/
theorem finsum_int {f : ℤ → G} (hf : f.HasFiniteSupport) :
    ∑ᶠ p, f p = ∑ᶠ i : ℕ, f i + ∑ᶠ i : ℕ, f (-1 - i) := by
  have h1 : Function.Injective fun i : ℕ => (i : ℤ) := fun i j h => Nat.cast_injective h
  have h2 : Function.Injective fun i : ℕ => -1 - (i : ℤ) := fun i j h => by
    have : -1 - (i : ℤ) = -1 - (j : ℤ) := h
    omega
  have h3 : Disjoint (Set.range fun i : ℕ => (i : ℤ)) (Set.range fun i : ℕ => -1 - (i : ℤ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have : -1 - (j : ℤ) = i := hj
    omega
  have h4 : (Set.range fun i : ℕ => (i : ℤ)) ∪ (Set.range fun i : ℕ => -1 - (i : ℤ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    rcases le_or_gt 0 p with hp | hp
    · exact Or.inl ⟨p.toNat, Int.toNat_of_nonneg hp⟩
    · exact Or.inr ⟨(-1 - p).toNat, by change -1 - ((-1 - p).toNat : ℤ) = p; omega⟩
  rw [← finsum_mem_range (f := f) h1, ← finsum_mem_range (f := f) h2,
    ← finsum_mem_union' h3 (hf.subset Set.inter_subset_right) (hf.subset Set.inter_subset_right), h4, finsum_mem_univ]

end Sums

/-! ### Truncated families and their products -/

section Truncated

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- A family `f(q,p)` is truncated if it vanishes for large `q`, and for large `p` as long as `q` is bounded below. -/
structure Truncated (f : ℤ → ℤ → M) : Prop where
  left : ∃ B : ℤ, ∀ q p, B ≤ q → f q p = 0
  right : ∀ A : ℤ, ∃ B : ℤ, ∀ q p, A ≤ q → B ≤ p → f q p = 0

/-- It is enough that `f(q,p) = 0` for large `q`, and for every `q` for large `p`. -/
theorem Truncated.of_forall {f : ℤ → ℤ → M} (h1 : ∃ B : ℤ, ∀ q p, B ≤ q → f q p = 0)
    (h2 : ∀ q, ∃ B : ℤ, ∀ p, B ≤ p → f q p = 0) : Truncated f := by
  obtain ⟨B, hB⟩ := h1
  choose C hC using h2
  refine ⟨⟨B, hB⟩, fun A => ?_⟩
  obtain ⟨D, hD⟩ := ((Finset.Icc A B).image C).exists_le
  refine ⟨D, fun q p hq hp => ?_⟩
  rcases le_or_gt B q with h | h
  · exact hB q p h
  · exact hC q p ((hD _ (Finset.mem_image_of_mem C (Finset.mem_Icc.mpr ⟨hq, h.le⟩))).trans hp)

/-- The values `f(q + j, r(j))`, `j ≥ 0`, of a truncated family have finite support. -/
theorem Truncated.finite {f : ℤ → ℤ → M} (hf : Truncated f) (q : ℤ) (r : ℕ → ℤ) :
    (fun j : ℕ => f (q + j) (r j)).HasFiniteSupport := by
  obtain ⟨B, hB⟩ := hf.left
  refine (Set.finite_Iio (B - q).toNat).subset fun j hj => ?_
  have : ¬ B ≤ q + j := fun hc => hj (hB _ _ hc)
  rw [Set.mem_Iio]
  omega

variable {R : Type*} [CommRing R] [Module R M] [Module R N] [Module R P] (β : M →ₗ[R] N →ₗ[R] P)

/-- The product of the series `∑ f(q,p) w^(-q-1) z^(-p-1)` and `∑ g(q,p) w^(-q-1) z^(-p-1)`, for a bilinear pairing `β`
of the coefficients. -/
def conv (f : ℤ → ℤ → M) (g : ℤ → ℤ → N) (q p : ℤ) : P :=
  ∑ᶠ x : ℤ × ℤ, β (f (q - 1 - x.1) (p - 1 - x.2)) (g x.1 x.2)

/-- The product does not depend on the order of the factors. -/
theorem conv_flip (f : ℤ → ℤ → M) (g : ℤ → ℤ → N) : conv β f g = conv β.flip g f := by
  funext q p
  rw [conv, conv, ← finsum_comp_equiv ((Equiv.subLeft (q - 1)).prodCongr (Equiv.subLeft (p - 1)))]
  refine finsum_congr fun x => ?_
  change β (f (q - 1 - (q - 1 - x.1)) (p - 1 - (p - 1 - x.2))) (g (q - 1 - x.1) (p - 1 - x.2)) = _
  rw [sub_sub_cancel, sub_sub_cancel, LinearMap.flip_apply]

variable {f : ℤ → ℤ → M} {g : ℤ → ℤ → N}

/-- The sum in `conv`, together with a sum over shifts by `j ≥ 0`, has finite support. -/
theorem conv_support_shift (hf : Truncated f) (hg : Truncated g) (q p : ℤ) : (fun y : ℕ × ℤ × ℤ =>
    β (f (q - 1 - y.2.1 + y.1) (p - 1 - y.2.2 - y.1)) (g y.2.1 y.2.2)).HasFiniteSupport := by
  obtain ⟨B, hB⟩ := hf.left
  obtain ⟨C, hC⟩ := hg.left
  obtain ⟨D, hD⟩ := hg.right (q - 1 - B)
  obtain ⟨E, hE⟩ := hf.right (q - 1 - C)
  refine Set.Finite.subset ((Set.finite_Iio (B - q + 1 + C).toNat).prod
    ((Set.finite_Icc (q - 1 - B) C).prod (Set.finite_Icc (p - 1 - (B - q + 1 + C).toNat - E) D))) ?_
  rintro ⟨j, r, s⟩ h
  have h1 : r < C := not_le.mp fun hc => h (by simp only [hC _ _ hc, map_zero])
  have h2 : q - 1 - r + j < B := not_le.mp fun hc => h (by simp only [hB _ _ hc, map_zero, LinearMap.zero_apply])
  have h3 : s < D := not_le.mp fun hc => h (by simp only [hD r s (by omega) hc, map_zero])
  have h4 : p - 1 - s - j < E := not_le.mp fun hc => h (by
    simp only [hE (q - 1 - r + j) _ (by omega) hc, map_zero, LinearMap.zero_apply])
  simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
  omega

/-- The sum in `conv` has finite support. -/
theorem conv_support (hf : Truncated f) (hg : Truncated g) (q p : ℤ) :
    (fun x : ℤ × ℤ => β (f (q - 1 - x.1) (p - 1 - x.2)) (g x.1 x.2)).HasFiniteSupport := by
  have h := (conv_support_shift β hf hg q p).fun_comp_of_injective (Prod.mk_right_injective 0)
  simpa only [Nat.cast_zero, add_zero, sub_zero] using h

/-- The product of two truncated families vanishes for large `q`. -/
theorem conv_left (hf : Truncated f) (hg : Truncated g) : ∃ B : ℤ, ∀ q p, B ≤ q → conv β f g q p = 0 := by
  obtain ⟨B, hB⟩ := hf.left
  obtain ⟨C, hC⟩ := hg.left
  refine ⟨B + C + 1, fun q p hq => finsum_eq_zero_of_forall_eq_zero fun x => ?_⟩
  rcases le_or_gt C x.1 with hx | hx
  · rw [hC _ _ hx, map_zero]
  · rw [hB _ _ (by omega), map_zero, LinearMap.zero_apply]

end Truncated

/-! ### Multiplication by powers of `z + ew` -/

section Powers

variable {R M N P : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- The product of the series `∑ f(q,p) w^(-q-1) z^(-p-1)` with `(z + ew)ˣ`, expanded in powers of `w`. -/
def binSum (e : R) (x : ℤ) (f : ℤ → ℤ → M) (q p : ℤ) : M :=
  ∑ᶠ j : ℕ, (e ^ j * genChoose (x : R) j) • f (q + j) (x + p - j)

/-- `binSum` as a finite sum, for a family that vanishes for `q ≥ B`. -/
theorem binSum_eq (e : R) (x : ℤ) {f : ℤ → ℤ → M} {B : ℤ} (hB : ∀ q p, B ≤ q → f q p = 0) {q : ℤ} {L : ℕ}
    (hL : B ≤ q + L) (p : ℤ) :
    binSum e x f q p = ∑ j ∈ Finset.range L, (e ^ j * genChoose (x : R) j) • f (q + j) (x + p - j) := by
  rw [binSum, ← finiteSum_eq_finsum, finiteSum_eq_sum_range]
  intro j hj
  rw [hB _ _ (by omega), smul_zero]

/-- If `f(q,p) = 0` for `q ≥ B`, then the same holds for the product with `(z + ew)ˣ`. -/
theorem binSum_eq_zero (e : R) (x : ℤ) {f : ℤ → ℤ → M} {B : ℤ} (hB : ∀ q p, B ≤ q → f q p = 0) (q p : ℤ)
    (hq : B ≤ q) : binSum e x f q p = 0 := by
  rw [binSum_eq e x hB (L := 0) (by omega), Finset.range_zero, Finset.sum_empty]

/-- `(z + ew)⁰ = 1`. -/
theorem binSum_zero (e : R) (f : ℤ → ℤ → M) : binSum e 0 f = f := by
  funext q p
  rw [binSum, finsum_eq_single _ 0]
  · simp
  · intro j hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Int.cast_zero, genChoose_zero_succ, mul_zero, zero_smul]

/-- The product of a truncated family with `(z + ew)ˣ` is truncated. -/
theorem Truncated.binSum {f : ℤ → ℤ → M} (hf : Truncated f) (e : R) (x : ℤ) : Truncated (binSum e x f) := by
  obtain ⟨B, hB⟩ := hf.left
  refine ⟨⟨B, binSum_eq_zero e x hB⟩, fun A => ?_⟩
  obtain ⟨C, hC⟩ := hf.right A
  refine ⟨C - x + (B - A).toNat, fun q p hq hp => ?_⟩
  rw [binSum_eq e x hB (L := (B - A).toNat) (by omega)]
  refine Finset.sum_eq_zero fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [hC _ _ (by omega) (by omega), smul_zero]

/-- The product with `(z + ew)ˣ` is additive in the family. -/
theorem binSum_add (e : R) (x : ℤ) {f g : ℤ → ℤ → M} (hf : Truncated f) (hg : Truncated g) (q p : ℤ) :
    binSum e x (fun q p => f q p + g q p) q p = binSum e x f q p + binSum e x g q p := by
  simp only [binSum, smul_add]
  exact finsum_add_distrib ((hf.finite q _).fun_smul_right _) ((hg.finite q _).fun_smul_right _)

/-- Vandermonde's identity: `(z + ew)ˣ(z + ew)ʸ = (z + ew)ˣ⁺ʸ`. -/
theorem binSum_binSum (e : R) (x y : ℤ) {f : ℤ → ℤ → M} (hf : ∃ B : ℤ, ∀ q p, B ≤ q → f q p = 0) :
    binSum e x (binSum e y f) = binSum e (x + y) f := by
  obtain ⟨B, hB⟩ := hf
  funext q p
  obtain ⟨L, hL⟩ : ∃ L : ℕ, B ≤ q + L := ⟨(B - q).toNat, by omega⟩
  rw [binSum_eq e x (binSum_eq_zero e y hB) hL, binSum_eq e (x + y) hB hL]
  have h : ∀ i ∈ Finset.range L, (e ^ i * genChoose (x : R) i) • binSum e y f (q + i) (x + p - i) =
      ∑ j ∈ Finset.range (L - i), (e ^ (i + j) * (genChoose (x : R) i * genChoose (y : R) j)) •
        f (q + (i + j : ℕ)) (x + y + p - (i + j : ℕ)) := fun i hi => by
    have := Finset.mem_range.mp hi
    rw [binSum_eq e y hB (L := L - i) (by omega), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : q + (i : ℤ) + j = q + (i + j : ℕ) := by push_cast; ring
    have e2 : y + (x + p - i) - j = x + y + p - (i + j : ℕ) := by push_cast; ring
    rw [smul_smul, e1, e2, pow_add]
    congr 1; ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_range_diag_flip L fun i j =>
    (e ^ (i + j) * (genChoose (x : R) i * genChoose (y : R) j)) • f (q + (i + j : ℕ)) (x + y + p - (i + j : ℕ))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_add, ← genChoose_add, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [Nat.add_sub_cancel' (by omega : i ≤ l)]

variable (β : M →ₗ[R] N →ₗ[R] P)

/-- A power of `z + ew` may be moved to the first factor of a product. -/
theorem binSum_conv (e : R) (x : ℤ) {f : ℤ → ℤ → M} {g : ℤ → ℤ → N} (hf : Truncated f) (hg : Truncated g) :
    binSum e x (conv β f g) = conv β (binSum e x f) g := by
  funext q p
  have h1 : ∀ (j : ℕ) (y : ℤ × ℤ), β (f (q + j - 1 - y.1) (x + p - j - 1 - y.2)) (g y.1 y.2) =
      β (f (q - 1 - y.1 + j) (x + p - 1 - y.2 - j)) (g y.1 y.2) := fun j y => by
    congr 3 <;> ring
  have h2 : ∀ (y : ℤ × ℤ) (j : ℕ), x + (p - 1 - y.2) - j = x + p - 1 - y.2 - j := fun y j => by ring
  have h3 := conv_support_shift β hf hg q (x + p)
  simp only [binSum, conv, h1, h2]
  rw [finsum_congr fun j => smul_finsum' _ (h3.fun_comp_of_injective (Prod.mk_right_injective j)),
    finsum_exchange (h3.fun_smul_right _)]
  refine finsum_congr fun y => ?_
  rw [← LinearMap.flip_apply, map_finsum _ ((hf.finite _ _).fun_smul_right _)]
  exact finsum_congr fun j => by rw [map_smul, LinearMap.flip_apply]

/-- A power of `z + ew` may be moved to the second factor of a product. -/
theorem binSum_conv' (e : R) (x : ℤ) {f : ℤ → ℤ → M} {g : ℤ → ℤ → N} (hf : Truncated f) (hg : Truncated g) :
    binSum e x (conv β f g) = conv β f (binSum e x g) := by
  rw [conv_flip, binSum_conv _ e x hg hf, conv_flip, LinearMap.flip_flip]

/-- A power of `z + ew` may be distributed over the factors of a product. -/
theorem binSum_conv_conv (e : R) (x y : ℤ) {f : ℤ → ℤ → M} {g : ℤ → ℤ → N} (hf : Truncated f) (hg : Truncated g) :
    binSum e (x + y) (conv β f g) = conv β (binSum e x f) (binSum e y g) := by
  rw [← binSum_binSum _ _ _ (conv_left β hf hg), binSum_conv' β _ _ hf hg, binSum_conv β _ _ hf (hg.binSum _ _)]

end Powers

/-! ### The Borcherds identity for three families -/

section Borcherds

variable {R M N P : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

variable (R) in
/-- The Borcherds identity for three families of vectors. In a module the families are `F(q,p) = a₍ₚ₎(b₍q₎v)`,
`G(p,q) = b₍q₎(a₍ₚ₎v)` and `H(k,q) = (a₍ₖ₎b)₍q₎v`. -/
def Borcherds (F G H : ℤ → ℤ → M) : Prop :=
  ∀ m n k : ℤ, binSum (1 : R) m H k n = binSum (-1 : R) k F n m - intSign R k • binSum (-1 : R) k G m n

/-- The same identity in the form of `VertexModule.borcherds`. -/
theorem borcherds_iff {F G : ℤ → ℤ → M} (H : ℤ → ℤ → M) (hF : Truncated F) (hG : Truncated G) :
    Borcherds R F G H ↔ ∀ m n k : ℤ, finiteSum (fun j => genChoose (m : R) j • H (k + j) (m + n - j)) =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
        (F (n + j) (m + k - j) - intSign R k • G (m + j) (n + k - j))) := by
  refine forall_congr' fun m => forall_congr' fun n => forall_congr' fun k => ?_
  have h1 := (hG.finite m fun j => n + k - j).fun_smul_right fun j => (-1 : R) ^ j * genChoose (k : R) j
  simp only [finiteSum_eq_finsum, binSum, smul_sub, one_pow, one_mul, add_comm k m, add_comm k n]
  rw [finsum_sub_distrib ((hF.finite n _).fun_smul_right _) (((hG.finite m _).fun_smul_right _).fun_smul_right _),
    smul_finsum' _ h1]
  simp only [smul_comm (intSign R k)]

/-- Additivity of the identity in the three families. -/
theorem Borcherds.add {F G H F' G' H' : ℤ → ℤ → M} (h : Borcherds R F G H) (h' : Borcherds R F' G' H')
    (hF : Truncated F) (hG : Truncated G) (hH : Truncated H) (hF' : Truncated F') (hG' : Truncated G')
    (hH' : Truncated H') :
    Borcherds R (fun q p => F q p + F' q p) (fun q p => G q p + G' q p) (fun q p => H q p + H' q p) := by
  intro m n k
  rw [binSum_add _ _ hF hF', binSum_add _ _ hG hG', binSum_add _ _ hH hH', h m n k, h' m n k, smul_add]
  abel

section Residue

variable {F G H : ℤ → ℤ → M} {K : ℤ}

/-- When `H(k,q) = 0` for `k ≥ K`, the products of `F` and `G` with `(z - w)ᴷ` agree. -/
theorem Borcherds.regular (h : Borcherds R F G H) (hK : ∀ k q, K ≤ k → H k q = 0) (q p : ℤ) :
    binSum (-1 : R) K G p q = intSign R K • binSum (-1 : R) K F q p := by
  have h1 := h p q K
  rw [binSum_eq_zero (1 : R) p hK _ _ le_rfl] at h1
  rw [sub_eq_zero.mp h1.symm, smul_smul, intSign_mul_self, one_smul]

/-- The coefficients of `(z - w)ᴷF` vanish for large `q` and for large `p`. -/
theorem Borcherds.bounded (h : Borcherds R F G H) (hF : Truncated F) (hG : Truncated G)
    (hK : ∀ k q, K ≤ k → H k q = 0) : ∃ C D : ℤ, ∀ q p, binSum (-1 : R) K F q p ≠ 0 → q < C ∧ p < D := by
  obtain ⟨C, hC⟩ := (hF.binSum (-1 : R) K).left
  obtain ⟨D, hD⟩ := (hG.binSum (-1 : R) K).left
  refine ⟨C, D, fun q p hqp => ⟨not_le.mp fun hc => hqp (hC _ _ hc), not_le.mp fun hc => hqp ?_⟩⟩
  have h1 := congrArg (intSign R K • ·) (h.regular hK q p)
  simp only [hD p q hc, smul_zero, smul_smul, intSign_mul_self, one_smul] at h1
  exact h1.symm

/-- The family `H` is determined by the coefficients `g` of `(z - w)ᴷF = (z - w)ᴷG`:
`H(K-1-j,s) = ∑ₚ C(-1-p,j) g(s-1-j-p,p)`. -/
theorem Borcherds.residue (h : Borcherds R F G H) (hF : Truncated F) (hG : Truncated G)
    (hK : ∀ k q, K ≤ k → H k q = 0) (j : ℕ) (s : ℤ) : H (K - 1 - j) s =
      ∑ᶠ p : ℤ, genChoose ((-1 - p : ℤ) : R) j • binSum (-1 : R) K F (s - 1 - j - p) p := by
  obtain ⟨C, D, hCD⟩ := h.bounded hF hG hK
  have hfin : (fun p : ℤ => binSum (-1 : R) K F (s - 1 - j - p) p).HasFiniteSupport :=
    (Set.finite_Icc (s - 1 - j - C) D).subset fun p hp => by
      have := hCD _ _ hp
      rw [Set.mem_Icc]
      omega
  -- the identity with the indices `(0, s, K-1-j)`, where `(z-w)^(K-1-j) = (z-w)^(-1-j) (z-w)^K`
  have h0 := h 0 s (K - 1 - j)
  have e0 : K - 1 - (j : ℤ) = -1 - j + K := by ring
  rw [binSum_zero, e0, ← binSum_binSum (-1 : R) (-1 - j) K hF.left, ← binSum_binSum (-1 : R) (-1 - j) K hG.left] at h0
  have hc : ∀ i : ℕ, (-1 : R) ^ i * genChoose ((-1 - (j : ℤ) : ℤ) : R) i = (Nat.choose (i + j) j : R) := fun i => by
    have e : (i : R) - ((-1 - (j : ℤ) : ℤ) : R) - 1 = ((i + j : ℕ) : R) := by push_cast; ring
    rw [genChoose_neg, e, genChoose_natCast, Nat.choose_symm_add]
  rw [e0, h0, finsum_int (hfin.fun_smul_right _), sub_eq_add_neg, add_comm, ← neg_smul]
  congr 1
  · -- the terms with `p ≥ 0` come from `G`
    rw [binSum, smul_finsum' _ (((hG.binSum (-1 : R) K).finite _ _).fun_smul_right _)]
    refine finsum_congr fun i => ?_
    have e1 : -1 - (j : ℤ) + s - i = s - 1 - j - i := by ring
    have e2 : genChoose ((-1 - (i : ℤ) : ℤ) : R) j = (-1 : R) ^ j * (Nat.choose (i + j) j : R) := by
      have e : (j : R) - ((-1 - (i : ℤ) : ℤ) : R) - 1 = ((i + j : ℕ) : R) := by push_cast; ring
      rw [← genChoose_natCast, ← e, ← genChoose_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have e3 : intSign R (-1 - j + K) * intSign R K = -(-1 : R) ^ j := by
      rw [intSign_add, mul_assoc, intSign_mul_self, mul_one, intSign_sub, intSign_neg_one, intSign_natCast, neg_one_mul]
    rw [h.regular hK, hc, e1, zero_add, e2, smul_smul, smul_smul]
    congr 1
    linear_combination (-(Nat.choose (i + j) j : R)) * e3
  · -- the terms with `p < 0` come from `F`; the binomial coefficient vanishes for `-1-j < p < 0`
    rw [← finsum_injective (i := fun i : ℕ => i + j) (add_left_injective j)]
    · refine finsum_congr fun i => ?_
      have e1 : -1 - (-1 - ((i + j : ℕ) : ℤ)) = ((i + j : ℕ) : ℤ) := by ring
      have e2 : s - 1 - (j : ℤ) - (-1 - ((i + j : ℕ) : ℤ)) = s + i := by push_cast; ring
      have e3 : -1 - (j : ℤ) + 0 - i = -1 - ((i + j : ℕ) : ℤ) := by push_cast; ring
      rw [hc, e1, e2, e3, Int.cast_natCast, genChoose_natCast]
    · intro b hb
      have h2 : b < j := not_le.mp fun hc => hb ⟨b - j, Nat.sub_add_cancel hc⟩
      have e1 : -1 - (-1 - (b : ℤ)) = b := by ring
      rw [e1, Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, zero_smul]

end Residue

variable (β : M →ₗ[R] N →ₗ[R] P)

/-- The product of `f` and `H`, in terms of the coefficients `g` of `(z - w)ᴷF = (z - w)ᴷG`. -/
theorem Borcherds.conv_eq {f : ℤ → ℤ → M} (hf : Truncated f) {F G H : ℤ → ℤ → N} (h : Borcherds R F G H)
    (hF : Truncated F) (hG : Truncated G) (hH : Truncated H) {K : ℤ} (hK : ∀ k q, K ≤ k → H k q = 0) (k n : ℤ) :
    ModeFamily.conv β f H k n = ∑ᶠ x : ℤ × ℤ, β (binSum (1 : R) (-1 - x.2) f (k - K) (n - 1 - x.1))
      (binSum (-1 : R) K F x.1 x.2) := by
  obtain ⟨C, D, hCD⟩ := h.bounded hF hG hK
  obtain ⟨B, hB⟩ := hf.left
  obtain ⟨E, hE⟩ := hf.right (k - K)
  set g := binSum (-1 : R) K F
  -- both sides are sums of the following terms over `j` and `x = (q, p)`
  let T : ℕ → ℤ × ℤ → P := fun j x =>
    genChoose ((-1 - x.2 : ℤ) : R) j • β (f (k - K + j) (-1 - x.2 + (n - 1 - x.1) - j)) (g x.1 x.2)
  have hT : (fun y : ℕ × ℤ × ℤ => T y.1 y.2).HasFiniteSupport := by
    refine Function.HasFiniteSupport.fun_smul_right _ (Set.Finite.subset ((Set.finite_Iio (B - (k - K)).toNat).prod
      ((Set.finite_Icc (n - 2 - (B - (k - K)).toNat - E - D) C).prod
        (Set.finite_Icc (n - 2 - (B - (k - K)).toNat - E - C) D))) ?_)
    rintro ⟨j, q, p⟩ hy
    obtain ⟨h1, h2⟩ := hCD q p fun hc => hy (by simp only [hc, map_zero])
    have h3 : k - K + j < B := not_le.mp fun hc => hy (by simp only [hB _ _ hc, map_zero, LinearMap.zero_apply])
    have h4 : -1 - p + (n - 1 - q) - j < E := not_le.mp fun hc => hy (by
      simp only [hE (k - K + j) _ (by omega) hc, map_zero, LinearMap.zero_apply])
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
    omega
  have h1 : ∀ x : ℤ × ℤ, β (binSum (1 : R) (-1 - x.2) f (k - K) (n - 1 - x.1)) (g x.1 x.2) = ∑ᶠ j, T j x := fun x => by
    rw [binSum, ← LinearMap.flip_apply, map_finsum _ ((hf.finite _ _).fun_smul_right _)]
    exact finsum_congr fun j => by rw [map_smul, LinearMap.flip_apply, one_pow, one_mul]
  rw [finsum_congr h1, ← finsum_exchange hT, conv, finsum_curry _ (conv_support β hf hH k n),
    ← finsum_injective (i := fun j : ℕ => K - 1 - (j : ℤ))
      (fun i j hij => by have : K - 1 - (i : ℤ) = K - 1 - j := hij; omega) fun r hr => ?_]
  · refine finsum_congr fun j => ?_
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun x => (x.1 - 1 - j - x.2, x.2)
        invFun := fun x => (x.1 + 1 + j + x.2, x.2)
        left_inv := fun x => Prod.ext (by change x.1 - 1 - j - x.2 + 1 + j + x.2 = x.1; ring) rfl
        right_inv := fun x => Prod.ext (by change x.1 + 1 + j + x.2 - 1 - j - x.2 = x.1; ring) rfl }
    rw [← finsum_comp_equiv e, finsum_curry _ ((hT.fun_comp_of_injective
      (Prod.mk_right_injective j)).fun_comp_of_injective e.injective)]
    refine finsum_congr fun s => ?_
    have h3 : (fun p : ℤ => g (s - 1 - j - p) p).HasFiniteSupport :=
      (Set.finite_Icc (s - 1 - j - C) D).subset fun p hp => by
        have := hCD _ _ hp
        rw [Set.mem_Icc]
        omega
    have e1 : k - 1 - (K - 1 - (j : ℤ)) = k - K + j := by ring
    change β (f (k - 1 - (K - 1 - (j : ℤ))) (n - 1 - s)) (H (K - 1 - j) s) = _
    rw [h.residue hF hG hK, map_finsum _ (h3.fun_smul_right _), e1]
    refine finsum_congr fun p => ?_
    have e2 : -1 - p + (n - 1 - (s - 1 - j - p)) - j = n - 1 - s := by ring
    change _ = genChoose ((-1 - p : ℤ) : R) j • β (f (k - K + j) (-1 - p + (n - 1 - (s - 1 - j - p)) - j))
      (g (s - 1 - j - p) p)
    rw [e2, map_smul]
  · have h2 : K ≤ r := not_lt.mp fun hc =>
      hr ⟨(K - 1 - r).toNat, by change K - 1 - ((K - 1 - r).toNat : ℤ) = r; omega⟩
    exact finsum_eq_zero_of_forall_eq_zero fun s => by simp only [hK r s h2, map_zero]

/-- **Products of families that satisfy the Borcherds identity satisfy it.** The identity with the indices
`(m, n, k)` for the products is the sum over `p, q` of the identities with the indices `(m-1-p, n-1-q, k-K)` for
`F, G, H`, paired with the coefficients of `(z - w)ᴷF' = (z - w)ᴷG'`. -/
theorem borcherds_conv {F G H : ℤ → ℤ → M} {F' G' H' : ℤ → ℤ → N} (h : Borcherds R F G H) (h' : Borcherds R F' G' H')
    (hF : Truncated F) (hG : Truncated G) (hH : Truncated H) (hF' : Truncated F') (hG' : Truncated G')
    (hH' : Truncated H') : Borcherds R (conv β F F') (conv β G G') (conv β H H') := by
  intro m n k
  obtain ⟨K, hK⟩ := hH'.left
  have h1 : ∀ x : ℤ × ℤ, β (intSign R (k - K) • binSum (-1 : R) (k - K) G (m - 1 - x.2) (n - 1 - x.1))
      (binSum (-1 : R) K F' x.1 x.2) = intSign R k • β (binSum (-1 : R) (k - K) G (m - 1 - x.2) (n - 1 - x.1))
        (binSum (-1 : R) K G' x.2 x.1) := fun x => by
    rw [h'.regular hK, map_smul, map_smul, LinearMap.smul_apply, smul_smul, intSign_sub]
  have h2 := conv_support β (hG.binSum (-1 : R) (k - K)) (hG'.binSum (-1 : R) K) m n
  have h3 : (fun x : ℤ × ℤ => β (intSign R (k - K) • binSum (-1 : R) (k - K) G (m - 1 - x.2) (n - 1 - x.1))
      (binSum (-1 : R) K F' x.1 x.2)).HasFiniteSupport := by
    simp only [h1]
    exact (h2.fun_comp_of_injective Prod.swap_injective).fun_smul_right _
  have eF : binSum (-1 : R) k (conv β F F') n m = ∑ᶠ x : ℤ × ℤ,
      β (binSum (-1 : R) (k - K) F (n - 1 - x.1) (m - 1 - x.2)) (binSum (-1 : R) K F' x.1 x.2) := by
    rw [← sub_add_cancel k K, binSum_conv_conv β _ _ _ hF hF', sub_add_cancel]
    rfl
  have eG : intSign R k • binSum (-1 : R) k (conv β G G') m n = ∑ᶠ x : ℤ × ℤ,
      β (intSign R (k - K) • binSum (-1 : R) (k - K) G (m - 1 - x.2) (n - 1 - x.1)) (binSum (-1 : R) K F' x.1 x.2) := by
    have e1 := binSum_conv_conv β (-1 : R) (k - K) K hG hG'
    rw [sub_add_cancel] at e1
    rw [e1, conv, smul_finsum' _ h2, ← finsum_comp_equiv (Equiv.prodComm ℤ ℤ)]
    exact finsum_congr fun x => (h1 x).symm
  rw [eF, eG, ← finsum_sub_distrib (conv_support β (hF.binSum _ _) (hF'.binSum _ _) n m) h3, binSum_conv β _ _ hH hH',
    h'.conv_eq β (hH.binSum _ _) hF' hG' hH' hK]
  refine finsum_congr fun x => ?_
  have e2 : -1 - x.2 + m = m - 1 - x.2 := by ring
  rw [binSum_binSum _ _ _ hH.left, e2, h (m - 1 - x.2) (n - 1 - x.1) (k - K), map_sub, LinearMap.sub_apply]

end Borcherds

/-! ### The families of a module -/

section Operators

variable {R U P : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup P] [Module R P]
  {A : ℤ → U →ₗ[R] Module.End R P} (hA : ∀ (a : U) (v : P), ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → A n a v = 0)

include hA

/-- The family `a₍ₚ₎(b₍q₎v)` is truncated. -/
theorem truncated_act_act (a b : U) (v : P) : Truncated fun q p => A p a (A q b v) := by
  obtain ⟨N, hN⟩ := hA b v
  refine Truncated.of_forall ⟨N, fun q p hq => by rw [hN q hq, map_zero]⟩ fun q => ?_
  obtain ⟨N', hN'⟩ := hA a (A q b v)
  exact ⟨N', hN'⟩

/-- If `f k = 0` for large `k`, then the family `(f k)₍q₎v` is truncated. -/
theorem truncated_act_prod {f : ℤ → U} (hf : ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → f n = 0) (v : P) :
    Truncated fun k q => A q (f k) v := by
  obtain ⟨N, hN⟩ := hf
  refine Truncated.of_forall ⟨N, fun k q hk => by rw [hN k hk, map_zero, LinearMap.zero_apply]⟩ fun k => ?_
  obtain ⟨N', hN'⟩ := hA (f k) v
  exact ⟨N', hN'⟩

end Operators

/-! ### Operators on a tensor product

The operators `∑ᵢ a₍ᵢ₎ ⊗ b₍ₙ₋ᵢ₋₁₎` are defined here for two arbitrary families of operators with the truncation
property, because the same construction is used for modules over vertex superalgebras
(`W1Infinity.BRST.Cohomology.ModuleTensor`). -/

section Convolution

variable {R V W M N : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {A : ℤ → V →ₗ[R] Module.End R M}
  {B : ℤ → W →ₗ[R] Module.End R N} (hA : ∀ a v, ∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → A n a v = 0)
  (hB : ∀ b x, ∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → B n b x = 0)

include hA hB in
/-- Let `a₍ₙ₎` and `b₍ₙ₎` be operators on `M` and `N` such that `a₍ₙ₎m = 0` and `b₍ₙ₎x = 0` for large `n`. Then only
finitely many of the operators `a₍ᵢ₎ ⊗ b₍ₙ₋ᵢ₋₁₎` do not annihilate a given vector of `M ⊗ N`. -/
theorem convAct_support (n : ℤ) (a : V) (b : W) (v : M ⊗[R] N) :
    (fun i : ℤ => TensorProduct.map (A i a) (B (n - i - 1) b) v).HasFiniteSupport := by
  induction v using TensorProduct.inductionOn with
  | tmul m x =>
    obtain ⟨C, hC⟩ := hA a m
    obtain ⟨D, hD⟩ := hB b x
    refine (Set.finite_Icc (n - 1 - D) (C : ℤ)).subset fun i hi => ?_
    have h1 : ¬ (C : ℤ) ≤ i := fun hc => hi (by
      simp only [TensorProduct.map_tmul, hC i hc, TensorProduct.zero_tmul])
    have h2 : ¬ (D : ℤ) ≤ n - i - 1 := fun hc => hi (by
      simp only [TensorProduct.map_tmul, hD _ hc, TensorProduct.tmul_zero])
    rw [Set.mem_Icc]
    omega
  | add v w hv hw => simp only [map_add]; exact hv.fun_add hw

/-- The operator `(a ⊗ b)₍ₙ₎ = ∑ᵢ a₍ᵢ₎ ⊗ b₍ₙ₋ᵢ₋₁₎` on `M ⊗ N`, for two families of operators. -/
def convActAux (n : ℤ) (a : V) (b : W) : Module.End R (M ⊗[R] N) where
  toFun v := ∑ᶠ i : ℤ, TensorProduct.map (A i a) (B (n - i - 1) b) v
  map_add' v w := by
    simp only [map_add]
    exact finsum_add_distrib (convAct_support hA hB n a b v) (convAct_support hA hB n a b w)
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum' c (convAct_support hA hB n a b v)).symm

private theorem convActAux_apply (n : ℤ) (a : V) (b : W) (v : M ⊗[R] N) : convActAux hA hB n a b v =
    ∑ᶠ i : ℤ, TensorProduct.map (A i a) (B (n - i - 1) b) v := rfl

/-- **The operators `(a ⊗ b)₍ₙ₎ = ∑ᵢ a₍ᵢ₎ ⊗ b₍ₙ₋ᵢ₋₁₎`** on `M ⊗ N` for two families of operators, linear in `a ⊗ b`. -/
def convAct (n : ℤ) : V ⊗[R] W →ₗ[R] Module.End R (M ⊗[R] N) :=
  TensorProduct.lift (LinearMap.mk₂ R (convActAux hA hB n)
    (fun a a' b => LinearMap.ext fun v => by
      simp only [LinearMap.add_apply, convActAux_apply, map_add, TensorProduct.map_add_left]
      exact finsum_add_distrib (convAct_support hA hB n a b v) (convAct_support hA hB n a' b v))
    (fun c a b => LinearMap.ext fun v => by
      simp only [LinearMap.smul_apply, convActAux_apply, map_smul, TensorProduct.map_smul_left]
      exact (smul_finsum' c (convAct_support hA hB n a b v)).symm)
    (fun a b b' => LinearMap.ext fun v => by
      simp only [LinearMap.add_apply, convActAux_apply, map_add, TensorProduct.map_add_right]
      exact finsum_add_distrib (convAct_support hA hB n a b v) (convAct_support hA hB n a b' v))
    (fun c a b => LinearMap.ext fun v => by
      simp only [LinearMap.smul_apply, convActAux_apply, map_smul, TensorProduct.map_smul_right]
      exact (smul_finsum' c (convAct_support hA hB n a b v)).symm))

/-- The operators on pure tensors, as a sum over all integers. -/
theorem convAct_tmul (n : ℤ) (a : V) (b : W) (m : M) (x : N) :
    convAct hA hB n (a ⊗ₜ b) (m ⊗ₜ x) = ∑ᶠ i : ℤ, A i a m ⊗ₜ[R] B (n - i - 1) b x := rfl

end Convolution

/-! ### Sums of pure tensors -/

section Tensors

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Two ways to write the sum of `f i ⊗ g j` over `i + j = n - 1`. -/
theorem finsum_tmul (f : ℤ → M) (g : ℤ → N) (n : ℤ) :
    ∑ᶠ i, f i ⊗ₜ[R] g (n - i - 1) = ∑ᶠ i, f (n - 1 - i) ⊗ₜ[R] g i := by
  rw [← finsum_comp_equiv (Equiv.subLeft (n - 1))]
  refine finsum_congr fun i => ?_
  have e : n - (n - 1 - i) - 1 = i := by ring
  change f (n - 1 - i) ⊗ₜ[R] g (n - (n - 1 - i) - 1) = _
  rw [e]

/-- The sum of `f i ⊗ g j` over `i + j = n - 1` has finite support, if `f` and `g` vanish for large indices. -/
theorem tmul_support {f : ℤ → M} {g : ℤ → N} (hf : ∃ B : ℕ, ∀ i : ℤ, (B : ℤ) ≤ i → f i = 0)
    (hg : ∃ B : ℕ, ∀ i : ℤ, (B : ℤ) ≤ i → g i = 0) (n : ℤ) : (fun i => f (n - 1 - i) ⊗ₜ[R] g i).HasFiniteSupport := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine (Set.finite_Icc (n - 1 - B) (C : ℤ)).subset fun i hi => ?_
  have h1 : ¬ (B : ℤ) ≤ n - 1 - i := fun hc => hi (by simp only [hB _ hc, TensorProduct.zero_tmul])
  have h2 : ¬ (C : ℤ) ≤ i := fun hc => hi (by simp only [hC _ hc, TensorProduct.tmul_zero])
  rw [Set.mem_Icc]
  omega

end Tensors

end ModeFamily

/-! ### The tensor product -/

namespace VertexModule

open ModeFamily

variable {R V W M N : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace TensorAux

/-- The products of `V ⊗ W` on pure tensors, as a sum over all integers. -/
theorem prod_tmul_finsum (n : ℤ) (a c : V) (b d : W) : prod (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) =
    ∑ᶠ i, prod (𝕜 := R) i a c ⊗ₜ[R] prod (𝕜 := R) (n - i - 1) b d := by
  obtain ⟨A, B, hA, hB⟩ := exists_bounds (R := R) n a c b d
  have e : ∀ i, n - i - 1 = n - 1 - i := fun i => by ring
  simp only [e]
  rw [prod_tmul n a c b d hA hB]
  refine (finsum_eq_finsetSum_of_support_subset _ fun i hi => ?_).symm
  rw [Finset.coe_Icc, Set.mem_Icc]
  exact ⟨not_lt.mp fun hc => hi (hA i hc), not_lt.mp fun hc => hi (hB i hc)⟩

variable [VertexModule R V M] [VertexModule R W N]

/-- The Borcherds identity of a module, as a relation between three families of vectors. -/
theorem borcherds_family (a b : V) (v : M) : Borcherds R (fun q p => act (R := R) p a (act (R := R) q b v))
    (fun p q => act (R := R) q b (act (R := R) p a v)) (fun k q => act (R := R) q (prod (𝕜 := R) k a b) v) :=
  (borcherds_iff _ (truncated_act_act truncation a b v) (truncated_act_act truncation b a v)).mpr (borcherds a b v)

/-- Only finitely many of the operators `a₍ᵢ₎ ⊗ b₍ₙ₋ᵢ₋₁₎` do not annihilate a given vector. -/
theorem tensorAct_support (n : ℤ) (a : V) (b : W) (v : M ⊗[R] N) : (fun i : ℤ =>
    TensorProduct.map (act (R := R) (M := M) i a) (act (R := R) (M := N) (n - i - 1) b) v).HasFiniteSupport :=
  convAct_support truncation truncation n a b v

variable (M N) in
/-- The operator `(a ⊗ b)₍ₙ₎ = ∑ᵢ a₍ᵢ₎ ⊗ b₍ₙ₋ᵢ₋₁₎` on `M ⊗ N`. -/
def tensorActAux (n : ℤ) (a : V) (b : W) : Module.End R (M ⊗[R] N) :=
  convActAux (A := act (R := R)) (B := act (R := R)) truncation truncation n a b

/-- The operator `(a ⊗ b)₍ₙ₎` on a vector. -/
theorem tensorActAux_apply (n : ℤ) (a : V) (b : W) (v : M ⊗[R] N) : tensorActAux M N n a b v =
    ∑ᶠ i : ℤ, TensorProduct.map (act (R := R) (M := M) i a) (act (R := R) (M := N) (n - i - 1) b) v := rfl

variable (R V W M N) in
/-- The action of `V ⊗ W` on `M ⊗ N`. -/
def tensorAct (n : ℤ) : V ⊗[R] W →ₗ[R] Module.End R (M ⊗[R] N) :=
  convAct (A := act (R := R)) (B := act (R := R)) truncation truncation n

/-- The action on pure tensors, as a sum over all integers. -/
theorem tensorAct_tmul (n : ℤ) (a : V) (b : W) (m : M) (x : N) : tensorAct R V W M N n (a ⊗ₜ b) (m ⊗ₜ x) =
    ∑ᶠ i : ℤ, act (R := R) i a m ⊗ₜ[R] act (R := R) (n - i - 1) b x := rfl

/-- `a ⊗ |0⟩` acts on the first factor. -/
theorem tensorAct_left (n : ℤ) (a : V) (m : M) (x : N) :
    tensorAct R V W M N n (a ⊗ₜ vac (𝕜 := R)) (m ⊗ₜ x) = act (R := R) n a m ⊗ₜ x := by
  rw [tensorAct_tmul, finsum_eq_single _ n fun i hi => by rw [vac_ne _ _ (by omega), TensorProduct.tmul_zero]]
  have e : n - n - 1 = -1 := by ring
  rw [e, vac_neg_one]

/-- `|0⟩ ⊗ b` acts on the second factor. -/
theorem tensorAct_right (n : ℤ) (b : W) (m : M) (x : N) :
    tensorAct R V W M N n (vac (𝕜 := R) ⊗ₜ b) (m ⊗ₜ x) = m ⊗ₜ act (R := R) n b x := by
  rw [tensorAct_tmul, finsum_eq_single _ (-1) fun i hi => by rw [vac_ne _ _ hi, TensorProduct.zero_tmul]]
  have e : n - -1 - 1 = n := by ring
  rw [e, vac_neg_one]

/-- The modes with large index annihilate a given vector. -/
theorem tensorAct_truncation (u : V ⊗[R] W) (v : M ⊗[R] N) :
    ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) ≤ n → tensorAct R V W M N n u v = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | tmul m x =>
      obtain ⟨B, hB⟩ := truncation (R := R) a m
      obtain ⟨C, hC⟩ := truncation (R := R) b x
      refine ⟨B + C, fun n hn => finsum_eq_zero_of_forall_eq_zero fun i => ?_⟩
      rcases le_or_gt (B : ℤ) i with hi | hi
      · rw [TensorProduct.map_tmul, hB i hi, TensorProduct.zero_tmul]
      · rw [TensorProduct.map_tmul, hC (n - i - 1) (by omega), TensorProduct.tmul_zero]
    | add v w hv hw =>
      obtain ⟨B, hB⟩ := hv
      obtain ⟨C, hC⟩ := hw
      exact ⟨B + C, fun n hn => by rw [map_add, hB n (by omega), hC n (by omega), add_zero]⟩
  | add u w hu hw =>
    obtain ⟨B, hB⟩ := hu
    obtain ⟨C, hC⟩ := hw
    exact ⟨B + C, fun n hn => by rw [map_add, LinearMap.add_apply, hB n (by omega), hC n (by omega), add_zero]⟩

/-- The vectors `(a ⊗ b)₍ₚ₎((c ⊗ d)₍q₎(m ⊗ x))` are the products of the families of `M` and `N`. -/
theorem tensorAct_tensorAct (a c : V) (b d : W) (m : M) (x : N) :
    (fun q p => tensorAct R V W M N p (a ⊗ₜ b) (tensorAct R V W M N q (c ⊗ₜ d) (m ⊗ₜ x))) =
      conv (TensorProduct.mk R M N) (fun q p => act (R := R) p a (act (R := R) q c m))
        (fun q p => act (R := R) p b (act (R := R) q d x)) := by
  funext q p
  rw [tensorAct_tmul, finsum_tmul (fun i => act (R := R) i c m) (fun i => act (R := R) i d x),
    map_finsum _ (tmul_support (truncation c m) (truncation d x) q), conv, finsum_curry _
      (conv_support _ (truncated_act_act truncation a c m) (truncated_act_act truncation b d x) q p)]
  exact finsum_congr fun i => finsum_tmul (fun j => act (R := R) j a (act (R := R) (q - 1 - i) c m))
    (fun j => act (R := R) j b (act (R := R) i d x)) p

/-- The vectors `((a ⊗ b)₍ₖ₎(c ⊗ d))₍q₎(m ⊗ x)` are the products of the families of `M` and `N`. -/
theorem tensorAct_prod (a c : V) (b d : W) (m : M) (x : N) :
    (fun k q => tensorAct R V W M N q (prod (𝕜 := R) k (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)) (m ⊗ₜ x)) =
      conv (TensorProduct.mk R M N) (fun k q => act (R := R) q (prod (𝕜 := R) k a c) m)
        (fun k q => act (R := R) q (prod (𝕜 := R) k b d) x) := by
  funext k q
  have h1 := VertexSuperAlgebra.truncation (𝕜 := R) a c
  have h2 := VertexSuperAlgebra.truncation (𝕜 := R) b d
  rw [prod_tmul_finsum, finsum_tmul (fun i => prod (𝕜 := R) i a c) (fun i => prod (𝕜 := R) i b d),
    ← LinearMap.flip_apply, map_finsum _ (tmul_support h1 h2 k), conv, finsum_curry _
      (conv_support _ (truncated_act_prod truncation h1 m) (truncated_act_prod truncation h2 x) k q)]
  exact finsum_congr fun i => finsum_tmul (fun j => act (R := R) j (prod (𝕜 := R) (k - 1 - i) a c) m)
    (fun j => act (R := R) j (prod (𝕜 := R) i b d) x) q

/-- The Borcherds identity for the action of `V ⊗ W` on `M ⊗ N`. -/
theorem tensorAct_borcherds (u w : V ⊗[R] W) (v : M ⊗[R] N) :
    Borcherds R (fun q p => tensorAct R V W M N p u (tensorAct R V W M N q w v))
      (fun p q => tensorAct R V W M N q w (tensorAct R V W M N p u v))
      (fun k q => tensorAct R V W M N q (prod (𝕜 := R) k u w) v) := by
  have h1 := truncated_act_act (tensorAct_truncation (R := R) (V := V) (W := W) (M := M) (N := N))
  have h2 : ∀ (u w : V ⊗[R] W) (v : M ⊗[R] N), Truncated fun k q => tensorAct R V W M N q (prod (𝕜 := R) k u w) v :=
    fun u w v => truncated_act_prod tensorAct_truncation (VertexSuperAlgebra.truncation u w) v
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simpa only [map_add, LinearMap.add_apply] using hu.add hu' (h1 _ _ _) (h1 _ _ _) (h2 _ _ _) (h1 _ _ _) (h1 _ _ _)
      (h2 _ _ _)
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      simpa only [map_add, LinearMap.add_apply] using hw.add hw' (h1 _ _ _) (h1 _ _ _) (h2 _ _ _) (h1 _ _ _)
        (h1 _ _ _) (h2 _ _ _)
    | tmul c d =>
      induction v using TensorProduct.inductionOn with
      | add v v' hv hv' =>
        simpa only [map_add] using hv.add hv' (h1 _ _ _) (h1 _ _ _) (h2 _ _ _) (h1 _ _ _) (h1 _ _ _) (h2 _ _ _)
      | tmul m x =>
        rw [tensorAct_tensorAct, tensorAct_tensorAct, tensorAct_prod]
        exact borcherds_conv _ (borcherds_family a c m) (borcherds_family b d x) (truncated_act_act truncation _ _ _)
          (truncated_act_act truncation _ _ _) (truncated_act_prod truncation (VertexSuperAlgebra.truncation a c) m)
          (truncated_act_act truncation _ _ _) (truncated_act_act truncation _ _ _)
          (truncated_act_prod truncation (VertexSuperAlgebra.truncation b d) x)

end TensorAux

open TensorAux

variable [VertexModule R V M] [VertexModule R W N]

/-- **The tensor product of a module over `V` and a module over `W`** is a module over `V ⊗ W`, with the action
`(a ⊗ b)₍ₙ₎(m ⊗ x) = ∑ᵢ a₍ᵢ₎m ⊗ b₍ₙ₋ᵢ₋₁₎x`. -/
@[reducible] def tensor : VertexModule R (V ⊗[R] W) (M ⊗[R] N) where
  act := tensorAct R V W M N
  truncation := tensorAct_truncation
  vac_neg_one v := by
    induction v using TensorProduct.inductionOn with
    | tmul m x => rw [vac_tensor, tensorAct_left, vac_neg_one]
    | add v w hv hw => rw [map_add, hv, hw]
  vac_ne n v hn := by
    induction v using TensorProduct.inductionOn with
    | tmul m x => rw [vac_tensor, tensorAct_left, vac_ne n m hn, TensorProduct.zero_tmul]
    | add v w hv hw => rw [map_add, hv, hw, add_zero]
  borcherds u w v := (borcherds_iff _ (truncated_act_act tensorAct_truncation u w v)
    (truncated_act_act tensorAct_truncation w u v)).mp (tensorAct_borcherds u w v)

/-- The action on pure tensors, as a sum over any interval that contains the support. -/
theorem tensor_act_tmul (n : ℤ) (a : V) (b : W) (m : M) (x : N) {A B : ℤ}
    (hA : ∀ i : ℤ, i < A → act (R := R) (n - i - 1) b x = 0) (hB : ∀ i : ℤ, B < i → act (R := R) i a m = 0) :
    (tensor : VertexModule R (V ⊗[R] W) (M ⊗[R] N)).act n (a ⊗ₜ b) (m ⊗ₜ x) =
      ∑ i ∈ Finset.Icc A B, act (R := R) i a m ⊗ₜ[R] act (R := R) (n - i - 1) b x := by
  change tensorAct R V W M N n (a ⊗ₜ b) (m ⊗ₜ x) = _
  rw [tensorAct_tmul, finsum_eq_finsetSum_of_support_subset]
  intro i hi
  rw [Finset.coe_Icc, Set.mem_Icc]
  exact ⟨not_lt.mp fun hc => hi (by simp only [hA i hc, TensorProduct.tmul_zero]),
    not_lt.mp fun hc => hi (by simp only [hB i hc, TensorProduct.zero_tmul])⟩

/-- The operators of `a ⊗ 1`. -/
theorem tensor_act_left (n : ℤ) (a : V) (m : M) (x : N) :
    (tensor : VertexModule R (V ⊗[R] W) (M ⊗[R] N)).act n (a ⊗ₜ vac (𝕜 := R)) (m ⊗ₜ x) = act (R := R) n a m ⊗ₜ x :=
  tensorAct_left n a m x

/-- The operators of `1 ⊗ b`. -/
theorem tensor_act_right (n : ℤ) (b : W) (m : M) (x : N) :
    (tensor : VertexModule R (V ⊗[R] W) (M ⊗[R] N)).act n (vac (𝕜 := R) ⊗ₜ b) (m ⊗ₜ x) = m ⊗ₜ act (R := R) n b x :=
  tensorAct_right n b m x

/-- The tensor product of the adjoint modules of `V` and `W` is the adjoint module of `V ⊗ W`. -/
theorem tensor_adjoint_act (n : ℤ) (u w : V ⊗[R] W) :
    (letI := adjoint R V; letI := adjoint R W; (tensor : VertexModule R (V ⊗[R] W) (V ⊗[R] W))).act n u w =
      prod (𝕜 := R) n u w := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hu']
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, map_add, hw, hw']
    | tmul c d => exact (prod_tmul_finsum n a c b d).symm

end VertexModule

end W1Infinity
