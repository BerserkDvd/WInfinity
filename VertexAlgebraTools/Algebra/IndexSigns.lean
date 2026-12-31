module

public import VertexAlgebraTools.Algebra.SignsAndSums
public import Mathlib.Data.Fintype.BigOperators

/-!
# Sets of even and odd indices, and their signs

Let the elements of a set `I` be even or odd. The parities `|a|`, `a ∈ I`, are given by a function `p : I → Parity`.
This file contains the signs for such indices and the numbers of the even and odd indices.

* `sgn R q` is **the sign** `(-1)^q` of a parity `q`, with values in the ring `R`.
* `triSign R p a b c` is **the sign of three indices**, `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}`. It is symmetric
  in its arguments, its square is one, and it is `(-1)^{|a|}` if two of the arguments are equal to `a`. The product
  `σ(a,b,c) σ(a,b,d)` is the sign for the exchange of the entries `(a, b)` and `(c, d)` of two matrices
  (`triSign_mul_triSign`). So this exchange changes `σ(a,b,d)` to `σ(a,b,c)` (`koszulSign_mul_triSign`), and the product
  of the signs of the four triples of four indices is one (`triSign_mul_triSign_comm`).
* `transposeSign R p a b` is **the sign of the transposition**, `τ(a,b) = (-1)^{|a|(1 + |b|)}`. The transposed matrix
  of a matrix `X` of fields is `(Xᵀ)^{ab} = τ(a,b) X^{ba}`. The transposition reverses the order of products of
  matrices whose entries supercommute (`transposeSign_mul`), and its square multiplies the entry `(a, b)` by
  `(-1)^{|a| + |b|}` (`transposeSign_mul_symm`).
* `sdim R p = ∑ₐ (-1)^{|a|}` is **the superdimension**, that is the number of the even indices minus the number of the
  odd ones (`sdim_eq`).
* The signs and the superdimension are integers (`intCast_sdim`). On a module over `R` they act in the same way as
  elements of `ℤ` and as elements of `R` (`koszulSign_zsmul`, `sgn_zsmul`, `triSign_zsmul`, `sdim_zsmul`).
* `exists_equiv_of_count`: **two sets of indices with the same numbers of even and odd indices** are related by a
  bijection that respects the parities. Conversely such a bijection preserves the numbers of the even and odd indices
  and the superdimension (`evenCount_comp_equiv`, `oddCount_comp_equiv`, `sdim_comp_equiv`).
* `evenCount_sum`, `oddCount_sum`, `sdim_sum`: the numbers of the even and odd indices and the superdimension for the
  union of two sets of indices. `count_even`, `count_odd`: the numbers if all indices have the same parity.
* `oneParity p`: the parities for `𝔤𝔩(M+1|L)`, if `p` are those for `𝔤𝔩(M|L)`. The additional even index is `none`.

*Source.* The two signs occur in the Yangian of `𝔤𝔩(M|N)`, see M. Nazarov, arXiv:2011.02361: `triSign` in the relations
(1.8), and `transposeSign` in the antiautomorphism of Proposition 1.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

/-! ### The sign of a parity -/

/-- The sign `(-1)^p`. -/
def sgn (R : Type*) [Ring R] (p : Parity) : R := Parity.koszulSign R Parity.odd p

section Sign

variable {R : Type*} [CommRing R]

variable (R) in
/-- The sign of the even parity is `1`. -/
theorem sgn_even : sgn R Parity.even = 1 := Parity.koszulSign_even_right R _

variable (R) in
/-- The sign of the odd parity is `-1`. -/
theorem sgn_odd : sgn R Parity.odd = -1 := Parity.koszulSign_odd_odd R

/-- The square of a sign is one. -/
theorem sgn_mul_self (p : Parity) : sgn R p * sgn R p = 1 := Parity.koszulSign_mul_self R _ _

/-- The sign of a sum of parities is the product of the signs. -/
theorem sgn_add (p q : Parity) : sgn R (p + q) = sgn R p * sgn R q := Parity.koszulSign_add_right R _ _ _

/-- The sign `(-1)^p` is `(-1)^{pp}`. -/
theorem sgn_eq (p : Parity) : sgn R p = Parity.koszulSign R p p := by cases p <;> rfl

end Sign

/-- A parity that occurs twice cancels. So a product of two matrices, whose entries `(a, b)` have the parities
`|a| + |b|`, has this property as well. -/
theorem parity_cancel (a b c : Parity) : a + b + (b + c) = a + c := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ### The numbers of even and odd indices -/

section Count

variable {R : Type*} [CommRing R] {I I' : Type*} [Fintype I] [Fintype I'] {p : I → Parity} {p' : I' → Parity}

variable (R) in
/-- The superdimension: the number of the even indices minus the number of the odd ones, as an element of `R`. -/
def sdim (p : I → Parity) : R := ∑ i, sgn R (p i)

/-- The number of even indices. -/
def evenCount (p : I → Parity) : ℕ := (Finset.univ.filter fun i => p i = Parity.even).card

/-- The number of odd indices. -/
def oddCount (p : I → Parity) : ℕ := (Finset.univ.filter fun i => p i = Parity.odd).card

/-- There are no even indices if and only if all indices are odd. -/
theorem evenCount_eq_zero_iff {p : I → Parity} : evenCount p = 0 ↔ ∀ a, p a = Parity.odd := by
  rw [evenCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h a => ?_, fun h a _ => by rw [h a]; decide⟩
  cases h2 : p a
  exacts [absurd h2 (h (Finset.mem_univ a)), rfl]

/-- The superdimension is the number of even minus the number of odd indices. -/
theorem sdim_eq (R : Type*) [CommRing R] (p : I → Parity) : sdim R p = (evenCount p : R) - oddCount p := by
  have h : ∀ i, sgn R (p i) = (if p i = Parity.even then (1 : R) else 0) - if p i = Parity.odd then (1 : R) else 0 :=
    fun i => by cases p i <;> simp [sgn]
  simp only [sdim, h, Finset.sum_sub_distrib, evenCount, oddCount, Finset.sum_boole]

omit [Fintype I] [Fintype I'] in
/-- The inverse of a bijection that respects the parities respects the parities. -/
theorem parity_symm (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) (a : I) : p a = p' (e.symm a) := by
  rw [hp, e.apply_symm_apply]

/-- A bijection that respects the parities preserves the number of the even indices. -/
theorem evenCount_comp_equiv (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) : evenCount p' = evenCount p :=
  Finset.card_equiv e fun a => by simp [hp]

/-- A bijection that respects the parities preserves the number of the odd indices. -/
theorem oddCount_comp_equiv (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) : oddCount p' = oddCount p :=
  Finset.card_equiv e fun a => by simp [hp]

/-- A bijection that respects the parities preserves the superdimension, the number of the even indices minus the number
of the odd indices. -/
theorem sdim_comp_equiv (R : Type*) [CommRing R] (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) : sdim R p' = sdim R p := by
  rw [sdim_eq, sdim_eq, evenCount_comp_equiv e hp, oddCount_comp_equiv e hp]

/-- **Sets of indices with the same numbers of even and odd indices**: there is a bijection that respects the
parities. -/
theorem exists_equiv_of_count (h0 : evenCount p' = evenCount p) (h1 : oddCount p' = oddCount p) :
    ∃ e : I' ≃ I, ∀ a, p' a = p (e a) := by
  classical
  have h : ∀ q, Nonempty ({a // p' a = q} ≃ {a // p a = q}) := fun q => ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases q
    · exact h0
    · exact h1)⟩
  exact ⟨Equiv.ofFiberEquiv fun q => (h q).some, fun a => (Equiv.ofFiberEquiv_map _ a).symm⟩

/-- The number of the even indices of the union of two sets of indices. -/
theorem evenCount_sum (p : I → Parity) (p' : I' → Parity) :
    evenCount (Sum.elim p p') = evenCount p + evenCount p' := by
  simp only [evenCount, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The number of the odd indices of the union of two sets of indices. -/
theorem oddCount_sum (p : I → Parity) (p' : I' → Parity) :
    oddCount (Sum.elim p p') = oddCount p + oddCount p' := by
  simp only [oddCount, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The superdimension of the union of two sets of indices is the sum of the two superdimensions. -/
theorem sdim_sum {R I₁ I₂ : Type*} [CommRing R] [Fintype I₁] [Fintype I₂] {p₁ : I₁ → Parity} {p₂ : I₂ → Parity}
    (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) : sdim R p = sdim R p₁ + sdim R p₂ := by
  rw [sdim, ← e.symm.sum_comp, Fintype.sum_sum_type]
  simp [sdim, hp]

/-- The parities of the indices of `I` and of one additional even index `none`. If `p` are the parities for `𝔤𝔩(M|L)`,
then these are the parities for `𝔤𝔩(M+1|L)`. -/
def oneParity {I : Type*} (p : I → Parity) : Option I → Parity := fun o => o.elim Parity.even p

/-- The superdimension of `𝔤𝔩(M+1|L)` is `1 + (M - L)`. -/
theorem sdim_oneParity {R : Type*} [CommRing R] (p : I → Parity) : sdim R (oneParity p) = 1 + sdim R p := by
  rw [sdim, Fintype.sum_option]
  exact congrArg (· + sdim R p) (sgn_even R)

/-- The numbers of the even and odd indices, if all indices are even. -/
theorem count_even : evenCount (fun _ : I => Parity.even) = Fintype.card I ∧ oddCount (fun _ : I => Parity.even) = 0 :=
  by simp [evenCount, oddCount]

/-- The numbers of the even and odd indices, if all indices are odd. -/
theorem count_odd : evenCount (fun _ : I => Parity.odd) = 0 ∧ oddCount (fun _ : I => Parity.odd) = Fintype.card I :=
  by simp [evenCount, oddCount]

end Count

/-! ### The sign of three indices -/

section Sign

variable (R : Type*) [CommRing R] {I : Type*} (p : I → Parity)

/-- **The sign** `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` of three indices with the parities `p`. -/
def triSign (a b c : I) : R :=
  Parity.koszulSign R (p a) (p b) * Parity.koszulSign R (p b) (p c) * Parity.koszulSign R (p c) (p a)

variable {R p}

/-- The sign is symmetric in the first two arguments. -/
theorem triSign_left_comm (a b c : I) : triSign R p a b c = triSign R p b a c := by
  simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> simp

/-- The sign is symmetric in the last two arguments. -/
theorem triSign_right_comm (a b c : I) : triSign R p a b c = triSign R p a c b := by
  simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> simp

/-- The sign is invariant under cyclic permutations. -/
theorem triSign_rotate (a b c : I) : triSign R p a b c = triSign R p b c a := by
  rw [triSign_left_comm, triSign_right_comm]

/-- The square of the sign is one. -/
theorem triSign_mul_self (a b c : I) : triSign R p a b c * triSign R p a b c = 1 := by
  simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> simp

/-- If all indices are even, the sign is one. -/
@[simp] theorem triSign_even (a b c : I) : triSign R (fun _ => Parity.even) a b c = 1 := by simp [triSign]

/-- If all parities change, `σ` changes to `-σ`. -/
theorem triSign_add_odd (a b c : I) : triSign R (fun i => p i + Parity.odd) a b c = -triSign R p a b c := by
  simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> simp

/-- The sign with two equal arguments, the first two: `σ(a,a,b) = (-1)^{|a|}`. -/
theorem triSign_self_left (a b : I) : triSign R p a a b = sgn R (p a) := by
  simp only [triSign]; cases p a <;> cases p b <;> simp [sgn]

/-- The sign with two equal arguments, the last two: `σ(a,b,b) = (-1)^{|b|}`. -/
theorem triSign_self_right (a b : I) : triSign R p a b b = sgn R (p b) := by
  rw [triSign_rotate, triSign_self_left]

/-- The sign with two equal arguments, the first and the last one: `σ(a,b,a) = (-1)^{|a|}`. -/
theorem triSign_self_outer (a b : I) : triSign R p a b a = sgn R (p a) := by
  rw [triSign_right_comm, triSign_self_left]

/-- **The relation with the sign of an exchange.** The entries `(a, b)` and `(c, d)` of two matrices have the parities
`|a| + |b|` and `|c| + |d|`. The sign for their exchange is `σ(a,b,c) σ(a,b,d)`. -/
theorem triSign_mul_triSign (a b c d : I) :
    triSign R p a b c * triSign R p a b d = Parity.koszulSign R (p a + p b) (p c + p d) := by
  simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> cases p d <;> simp

/-- The sign for the exchange of the entries `(a, b)` and `(c, d)` of two matrices changes `σ(a,b,d)` to `σ(a,b,c)`. -/
theorem koszulSign_mul_triSign (a b c d : I) :
    Parity.koszulSign R (p a + p b) (p c + p d) * triSign R p a b d = triSign R p a b c := by
  rw [← triSign_mul_triSign, mul_assoc, triSign_mul_self, mul_one]

/-- The sign for the exchange of the entries `(a, b)` and `(c, a)` of two matrices. It occurs if the factors of the
product `∑ₐ X^{ca} Y^{ab}` are written in the other order. -/
theorem koszulSign_common (a b c : I) :
    Parity.koszulSign R (p a + p b) (p c + p a) = sgn R (p a) * triSign R p a b c := by
  rw [← triSign_mul_triSign, triSign_self_outer, mul_comm]

/-- **The product of the signs of the four triples of four indices is one**, in the form
`σ(a,b,c) σ(a,b,d) = σ(c,d,a) σ(c,d,b)`. -/
theorem triSign_mul_triSign_comm (a b c d : I) :
    triSign R p a b c * triSign R p a b d = triSign R p c d a * triSign R p c d b := by
  rw [triSign_mul_triSign, triSign_mul_triSign, Parity.koszulSign_comm]

/-- Ring homomorphisms preserve the sign. -/
theorem map_triSign {S : Type*} [CommRing S] (f : R →+* S) (a b c : I) :
    f (triSign R p a b c) = triSign S p a b c := by
  simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> simp

/-! ### The sign of the transposition -/

variable (R p) in
/-- **The sign of the transposition** `τ(a,b) = (-1)^{|a|(1 + |b|)}` for matrix indices with the parities `p`. The
transposed matrix of a matrix `X` of fields is `(Xᵀ)^{ab} = τ(a,b) X^{ba}`. -/
def transposeSign (a b : I) : R := Parity.koszulSign R (p a) (p b + .odd)

/-- On the diagonal the sign is one. -/
@[simp] theorem transposeSign_self (a : I) : transposeSign R p a a = 1 := by
  simp only [transposeSign]; cases p a <;> simp

/-- If all indices are even, the sign is one. -/
@[simp] theorem transposeSign_even (a b : I) : transposeSign R (fun _ => Parity.even) a b = 1 := by
  simp [transposeSign]

/-- The square of the sign is one. -/
theorem transposeSign_mul_self (a b : I) : transposeSign R p a b * transposeSign R p a b = 1 :=
  Parity.koszulSign_mul_self R _ _

/-- **The square of the transposition** multiplies the entry `(a, b)` by `τ(a,b) τ(b,a) = (-1)^{|a| + |b|}`. -/
theorem transposeSign_mul_symm (a b : I) : transposeSign R p a b * transposeSign R p b a = sgn R (p a + p b) := by
  simp only [transposeSign, sgn]; cases p a <;> cases p b <;> simp

/-- The sign of the inverse of the transposition: `(-1)^{|a| + |b|} τ(a,b) = τ(b,a)`. -/
theorem sgn_mul_transposeSign (a b : I) : sgn R (p a + p b) * transposeSign R p a b = transposeSign R p b a := by
  rw [← transposeSign_mul_symm, mul_right_comm, transposeSign_mul_self, one_mul]

/-- **The sign for products of matrices**: `τ(a,e) τ(e,b)` is `τ(a,b)` times the sign for the exchange of the entries
`(b, e)` and `(e, a)`. -/
theorem transposeSign_mul (a e b : I) : transposeSign R p a e * transposeSign R p e b =
    transposeSign R p a b * Parity.koszulSign R (p b + p e) (p e + p a) := by
  simp only [transposeSign]; cases p a <;> cases p b <;> cases p e <;> simp

/-- The sign for the exchange of the entries `(a, e)` and `(e, b)` of two matrices changes `τ(a,e) τ(e,b)` to
`τ(a,b)`. -/
theorem koszulSign_mul_transposeSign (a e b : I) : Parity.koszulSign R (p a + p e) (p e + p b) *
    (transposeSign R p a e * transposeSign R p e b) = transposeSign R p a b := by
  simp only [transposeSign]; cases p a <;> cases p b <;> cases p e <;> simp

/-- Ring homomorphisms preserve the sign. -/
theorem map_transposeSign {S : Type*} [CommRing S] (f : R →+* S) (a b : I) :
    f (transposeSign R p a b) = transposeSign S p a b := by
  simp only [transposeSign]; cases p a <;> cases p b <;> simp

end Sign

/-! ### The signs as integers -/

section Integers

variable {M : Type*} [AddCommGroup M]

/-- On a module over `R` the sign `(-1)^{qr}` acts in the same way as an integer and as an element of `R`. -/
theorem koszulSign_zsmul (R : Type*) [Ring R] [Module R M] (q r : Parity) (x : M) :
    Parity.koszulSign ℤ q r • x = Parity.koszulSign R q r • x := by
  cases q <;> cases r <;> simp

/-- On a module over `R` the sign `(-1)^q` acts in the same way as an integer and as an element of `R`. -/
theorem sgn_zsmul (R : Type*) [Ring R] [Module R M] (q : Parity) (x : M) : sgn ℤ q • x = sgn R q • x :=
  koszulSign_zsmul R _ _ _

variable (R : Type*) [CommRing R] [Module R M] {I : Type*} (p : I → Parity)

/-- On a module over `R` the sign of three indices acts in the same way as an integer and as an element of `R`. -/
theorem triSign_zsmul (a b c : I) (x : M) : triSign ℤ p a b c • x = triSign R p a b c • x := by
  simp only [triSign, mul_smul, koszulSign_zsmul R]

/-- On a module over `R` the superdimension acts in the same way as an integer and as an element of `R`. -/
theorem sdim_zsmul [Fintype I] (x : M) : sdim ℤ p • x = sdim R p • x := by
  simp only [sdim, Finset.sum_smul, sgn_zsmul R]

/-- The superdimension as an element of `R` is the image of the integer. -/
theorem intCast_sdim (R : Type*) [CommRing R] {I : Type*} [Fintype I] (p : I → Parity) :
    ((sdim ℤ p : ℤ) : R) = sdim R p := by
  rw [sdim_eq, sdim_eq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

end Integers

end VertexAlgebraTools
