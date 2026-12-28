module

public import W1Infinity.BRST.Hook.Hat
public import W1Infinity.BRST.Hook.HatCharge
public import W1Infinity.BRST.Hook.HatLie
public import W1Infinity.BRST.Hook.Fields
public import W1Infinity.BRST.Lines

/-!
# The closed vectors, the coset, and the invariants for the upper bound

The Drinfeld–Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))` is the cohomology of the complex `HookComplex p q Ψ`. This file
contains the definitions for its description by the affine algebra `NegAlgebra p q Ψ` of `𝔭`.

* `toComplex p q Ψ`: the homomorphism from the affine algebra of `𝔭` to the BRST complex that maps the generators to the
  hatted currents. `hookClosed p q Ψ` is the vertex subalgebra of the vectors whose images are closed. These images are
  the cocycles that are formed with the hatted currents alone. The homomorphism `hookClass` in `Structure` maps them to
  their classes in the reduction.
* `neg_zero`, `neg_one`, `neg_ge_two`: the operator products of the generators `Ê_rs`. In particular the matrix units
  of every column generate an affine general linear superalgebra (`column_hasOPE`). For the column `q` this is
  `𝔤𝔩(M+1|L)` of the level `Ψ` (`blockCurr_hasOPE`), and it contains `𝔤𝔩(M|L)` of the level `Ψ - 1`
  (`innerCurr_hasOPE`).
* `hookCoset p q Ψ`: the elements of `hookClosed p q Ψ` that commute with the hatted currents of `𝔤𝔩(M|L)`.
* `hookWeight p q Ψ`: the conformal weights `1 + col r - col s` of `Ê_rs`, in units of `1/2`.
* `hookInv K p n`: the invariants of `𝔤𝔩(M|L)` in the algebra of commuting fields `c_0, …, c_{n-1}` of the weights
  `1, …, n` and of pairs `y_a`, `x_a` that are formed with the letters `c_k₍₋ₘ₎`, `y_a₍₋ₘ₎`, `m ≥ 1`, and `x_a₍₋ₘ₎`,
  `m ≥ n + 1`. Here `y_a` has the weight one, `x_a` the weight zero (`hookFreeWeight`). For irrational `Ψ` the dimension
  of `hookCoset p q Ψ` in every weight is at most that of `hookInv K p n` (`finrank_hookCoset_le` in `HookBound`).
* `hookLevel`, `hookBox`: the level and the box `(L, M, M + n)` of the corner algebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-! ### The invariants -/

section Invariants

variable (K : Type*) [Field K] {I : Type*} [DecidableEq I] (p : I → Parity) (n : ℕ)

/-- Commuting fields `c_0, …, c_{n-1}` without singular products, and the pairs `y_a`, `x_a`. -/
abbrev hookFree : LinearOPE K (Fin n ⊕ (I ⊕ I)) := heisPairOPE (fun _ => 0) p

/-- The weights of the fields `c_0, …, c_{n-1}`: `c_k` has the weight `k + 1`. -/
def hookCurrentWeight : Weight (heisOPE fun _ : Fin n => (0 : K)) where
  scale := 2
  wt k := 2 * (k + 1)
  lin _ _ _ h := by simp [heisOPE] at h
  simple _ _ _ := rfl
  double _ _ _ := ite_self _

/-- The weights: `c_k` has the weight `k + 1`, `y_a` the weight one, `x_a` the weight zero. -/
def hookFreeWeight : Weight (hookFree K p n) := (hookCurrentWeight K n).sum (ghostWeight p) rfl

/-- The invariants of `𝔤𝔩(M|L)` that are formed with the letters `c_k₍₋ₘ₎`, `y_a₍₋ₘ₎`, `m ≥ 1`, and `x_a₍₋ₘ₎`,
`m ≥ n + 1`. -/
abbrev hookInv [Algebra ℚ K] : Submodule K (hookFree K p n).Voa := heisPairInv (fun _ => 0) p n

variable [Fintype I]

/-- The box `(L, M, M + n)`. -/
def hookBox : Box := ![oddCount p, evenCount p, evenCount p + n]

variable {K} in
/-- The level `n/Ψ - (M - L)/(Ψ(Ψ-1))` of the corner algebra. -/
def hookLevel (Ψ : K) : K := n * Ψ⁻¹ - sdim K p / (Ψ * (Ψ - 1))

end Invariants

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### Closed vectors -/

/-- The homomorphism from the affine algebra of `𝔭` to the complex that maps the generators to the hatted currents. -/
def toComplex : VertexAlgHom K (NegAlgebra p q Ψ) (HookComplex p q Ψ) := (hat_hasOPE p q Ψ).lift

/-- **The closed vectors** in the affine algebra of `𝔭`: the vectors `v` with `Qv = 0` in the complex. They form a
vertex subalgebra, because `Q` is the zero mode of a homogeneous vector and `toComplex` is a homomorphism. -/
def hookClosed : VertexSubalgebra K (NegAlgebra p q Ψ) :=
  Cohomology.comapSubalgebra (toComplex p q Ψ) (Cohomology.zeroKer {(hookMatter p q Ψ).q} <| by
    rintro _ rfl
    exact ⟨Parity.odd, (hookMatter p q Ψ).q_par⟩)

/-- The elements of `hookClosed`. -/
theorem mem_hookClosed {v : NegAlgebra p q Ψ} :
    v ∈ (hookClosed p q Ψ).carrier ↔ (hookMatter p q Ψ).Q (toComplex p q Ψ v) = 0 := by
  rw [hookClosed, Cohomology.comapSubalgebra, Submodule.mem_comap, Cohomology.mem_zeroKer, Set.forall_mem_singleton]
  rfl

/-! ### The currents of the columns -/

omit [Algebra ℚ K] in
/-- The hatted current of a matrix unit of degree `≤ 0` is a generator. -/
theorem neg_eq_gen {z : Row n I × Row n I} (hz : deg q z ≤ 0) :
    neg p q Ψ z.1 z.2 = Voa.gen (negOPE p q Ψ) ⟨z, hz⟩ := dite_eq_left hz

/-- The simple poles in the products of the hatted currents, for two matrix units of degree `≤ 0`. -/
theorem neg_zero {x y : Row n I × Row n I} (hx : deg q x ≤ 0) (hy : deg q y ≤ 0) :
    prod (𝕜 := K) 0 (neg p q Ψ x.1 x.2) (neg p q Ψ y.1 y.2) =
      (if x.2 = y.1 then neg p q Ψ x.1 y.2 else 0) -
        Parity.koszulSign K (rowParity p x.1 + rowParity p x.2) (rowParity p y.1 + rowParity p y.2) •
          (if y.2 = x.1 then neg p q Ψ y.1 x.2 else 0) := by
  rw [neg_eq_gen p q Ψ hx, neg_eq_gen p q Ψ hy, (gen_hasOPE (negOPE p q Ψ)).zero, ← linComb_negOPE p q Ψ ⟨x, hx⟩
    ⟨y, hy⟩ fun z => neg p q Ψ z.1 z.2, show (negOPE p q Ψ).simple _ _ = 0 from rfl, zero_smul, add_zero]
  exact congrArg (fun v => Finsupp.linearCombination K v _) (funext fun z => (neg_eq_gen p q Ψ z.2).symm)

/-- The double poles in the products of the hatted currents. -/
theorem neg_one {x y : Row n I × Row n I} (hx : deg q x ≤ 0) (hy : deg q y ≤ 0) :
    prod (𝕜 := K) 1 (neg p q Ψ x.1 x.2) (neg p q Ψ y.1 y.2) = columnForm p q Ψ x y • vac (𝕜 := K) := by
  rw [neg_eq_gen p q Ψ hx, neg_eq_gen p q Ψ hy, (gen_hasOPE (negOPE p q Ψ)).one]
  rfl

/-- There are no higher poles in the products of the hatted currents. -/
theorem neg_ge_two {x y : Row n I × Row n I} (hx : deg q x ≤ 0) (hy : deg q y ≤ 0) {m : ℤ} (hm : 2 ≤ m) :
    prod (𝕜 := K) m (neg p q Ψ x.1 x.2) (neg p q Ψ y.1 y.2) = 0 := by
  rw [neg_eq_gen p q Ψ hx, neg_eq_gen p q Ψ hy, (gen_hasOPE (negOPE p q Ψ)).ge_two _ _ _ hm]

/-- The hatted currents are homogeneous. -/
theorem neg_homog (r s : Row n I) :
    proj (𝕜 := K) (rowParity p r + rowParity p s) (neg p q Ψ r s) = neg p q Ψ r s := by
  by_cases h : deg q (r, s) ≤ 0
  · rw [neg_eq_gen p q Ψ (z := (r, s)) h]
    exact (gen_hasOPE (negOPE p q Ψ)).homog ⟨(r, s), h⟩
  · rw [neg, dite_eq_right h, map_zero]

/-- **The currents of a column.** Let `t` be an injective map from a set of indices to the rows of the column `i`. The
currents of these rows have the operator products of a general linear superalgebra, with the form of the column. -/
theorem column_hasOPE {J : Type*} [DecidableEq J] {t : J → Row n I} (ht : Function.Injective t) {i : Fin n}
    (hi : ∀ a, col q (t a) = i) :
    HasOPE (glOPE (fun a => rowParity p (t a)) (Ψ - columnDim p q i) 1) fun x : J × J => neg p q Ψ (t x.1) (t x.2) := by
  have h0 : ∀ x : J × J, deg q (t x.1, t x.2) = 0 := fun x => by unfold deg; rw [hi, hi, sub_self]
  refine ⟨fun x => neg_homog p q Ψ _ _, fun x y => ?_, fun x y => ?_, fun x y m hm => ?_⟩
  · refine (neg_zero p q Ψ (h0 x).le (h0 y).le).trans ?_
    change _ = Finsupp.linearCombination K _ (glBracket _ x y) + (0 : K) • _
    rw [linComb_glBracket, zero_smul, add_zero]
    simp only [ht.eq_iff]
  · refine (neg_one p q Ψ (h0 x).le (h0 y).le).trans (congrArg (· • _) ?_)
    rw [columnForm, ite_eq_left ⟨h0 x, h0 y, by rw [hi, hi]⟩, hi]
    simp only [glOPE, strForm, strace, ht.eq_iff, one_mul]
  · exact neg_ge_two p q Ψ (h0 x).le (h0 y).le hm

/-- The currents of `𝔤𝔩(M|L)` in the affine algebra of `𝔭`. -/
def innerCurr (x : I × I) : NegAlgebra p q Ψ := neg p q Ψ (.inr x.1) (.inr x.2)

/-- The currents of `𝔤𝔩(M|L)` have the level `Ψ - 1`. -/
theorem innerCurr_hasOPE : HasOPE (glOPE p (Ψ - 1 - sdim K p) 1) (innerCurr p q Ψ) := by
  have h := column_hasOPE p q Ψ (t := (.inr : I → Row n I)) Sum.inr_injective (i := q) fun _ => rfl
  rw [columnDim, ite_eq_left rfl, ← sub_sub] at h
  exact h

/-- The currents of `𝔤𝔩(M+1|L)` in the column `q` have the level `Ψ`. -/
theorem blockCurr_hasOPE : HasOPE (glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1) (blockCurr p q Ψ) := by
  have h := column_hasOPE p q Ψ (blockRow_injective q) (i := q) (by rintro (_ | _) <;> rfl)
  have h1 : (fun a : Option I => rowParity p (blockRow q a)) = oneParity p := by funext o; cases o <;> rfl
  have h2 : columnDim (K := K) p q q = sdim K (oneParity p) := by
    rw [columnDim, ite_eq_left rfl, sdim_oneParity]
  rw [h1, h2] at h
  exact h

/-- **The coset**: the closed vectors that commute with the currents of `𝔤𝔩(M|L)`. -/
def hookCoset : VertexSubalgebra K (NegAlgebra p q Ψ) where
  carrier := (hookClosed p q Ψ).carrier ⊓ (commutant K (innerCurr_hasOPE p q Ψ).homog).carrier
  proj_mem' r _ hx := ⟨(hookClosed p q Ψ).proj_mem' r hx.1, (commutant K _).proj_mem' r hx.2⟩
  vac_mem' := ⟨(hookClosed p q Ψ).vac_mem', (commutant K _).vac_mem'⟩
  T_mem' hx := ⟨(hookClosed p q Ψ).T_mem' hx.1, (commutant K _).T_mem' hx.2⟩
  prod_mem' m _ _ hx hy := ⟨(hookClosed p q Ψ).prod_mem' m hx.1 hy.1, (commutant K _).prod_mem' m hx.2 hy.2⟩

/-- The conformal weights in the affine algebra of `𝔭`: the weight of `Ê_rs` is `1 + col r - col s`. -/
def hookWeight : Weight (negOPE p q Ψ) where
  scale := 2
  wt x := 2 * (1 + ((col q x.1.1 : ℕ) - (col q x.1.2 : ℕ)))
  lin x y c hc := by
    have h := Finsupp.mem_support_iff.mp hc
    have h1 := deg_of_mem_support (K := K) p q (x := x.1) (y := y.1) (c := c.1) (Finsupp.mem_support_iff.mpr h)
    have hx := x.2
    have hy := y.2
    have hc := c.2
    unfold deg at h1 hx hy hc
    omega
  simple _ _ _ := rfl
  double x y h := ite_eq_right fun h1 => h <| by
    have hx := h1.1
    have hy := h1.2.1
    unfold deg at hx hy
    omega

omit [Algebra ℚ K] in
/-- The weight of a hatted current in units of `1/2`, expressed by its degree. -/
theorem hookWeight_wt (x : Neg I q) : ((hookWeight p q Ψ).wt x : ℤ) = 2 * (1 - deg q x.1) := by
  have h := x.2
  change ((2 * (1 + ((col q x.1.1 : ℕ) - (col q x.1.2 : ℕ))) : ℕ) : ℤ) = _
  unfold deg at h ⊢
  omega

end W1Infinity.BRST.Hook
