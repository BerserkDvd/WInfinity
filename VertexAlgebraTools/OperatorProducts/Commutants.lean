module

public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Sums and restrictions of currents, and their commutants

* `HasOPE.add`: the sum of two commuting families with the same linear part.
* `HasOPE.restrict`: the currents of a block `gl(I') ⊆ gl(I)`.
* `commutant φ`: the vertex subalgebra of the vectors that commute with a family of homogeneous vectors.
* `sdim R p`: the superdimension, that is the number of the even indices minus the number of the odd ones (`sdim_eq`).
* `VGl p Ψ`: the affine vertex superalgebra of `gl(I)` of the level `Ψ`. The form of the currents is
  `κ(x, y) = (Ψ - sdim p) str(xy) + str(x) str(y)`. Then `2κ` plus the Killing form is `2Ψ str(xy)`
  (`isSugawaraForm_glForm` in `VertexAlgebraTools.GeneralLinear.Definition`). So there is a Sugawara vector if `Ψ` is a
  unit, and `Ψ = 0` is the critical level.
* `exists_equiv_of_count`: **two sets of indices with the same numbers of even and odd indices** are related by a
  bijection that respects the parities. Conversely such a bijection preserves the numbers of the even and odd indices
  and the superdimension (`evenCount_comp_equiv`, `oddCount_comp_equiv`, `sdim_comp_equiv`).
* `evenCount_sum`, `oddCount_sum`, `sdim_sum`: the numbers of the even and odd indices and the superdimension for the
  union of two sets of indices. `count_even`, `count_odd`: the numbers if all indices have the same parity.
* `oneParity p`: the parities for `𝔤𝔩(M+1|L)`, if `p` are those for `𝔤𝔩(M|L)`. The additional even index is `none`.

*Sources.* Commutants of vertex algebras: Frenkel and Zhu, Duke Math. J. 66 (1992), 123; see also Definition 2.9 of Lian
and Linshaw, arXiv:math/0605174.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Commuting vectors -/

section Symmetry

variable {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- Commutativity of homogeneous vectors is symmetric. -/
theorem super_prod_nonneg_symm {p q : Parity} {a b : W} (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b)
    (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a b = 0) (n : ℕ) : prod (𝕜 := R) (n : ℤ) b a = 0 := by
  rw [skew_symmetry (𝕜 := R) _ hb ha, finiteSum_eq_zero fun j => ?_, smul_zero]
  rw [← Nat.cast_add, h, Function.iterate_fixed (map_zero _), smul_zero]

/-- The modes of commuting homogeneous vectors commute up to sign. -/
theorem super_modes_comm {p q : Parity} {a b : W} (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b)
    (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a b = 0) (m n : ℤ) (c : W) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n b c) =
      Parity.koszulSign R p q • prod (𝕜 := R) n b (prod (𝕜 := R) m a c) := by
  have e := borcherds_comm (𝕜 := R) c m n ha hb
  rwa [finiteSum_eq_zero fun j => by rw [h, map_zero, LinearMap.zero_apply, smul_zero], sub_eq_zero] at e

/-- A mode of a homogeneous vector `k` on `x₍₋₁₎y`, when `k₍ₙ₎x = 0` for `n ≥ 1`. -/
theorem mode_normal {p q : Parity} {k x : W} (hk : proj (𝕜 := R) p k = k) (hx : proj (𝕜 := R) q x = x)
    (h1 : ∀ n : ℕ, n ≠ 0 → prod (𝕜 := R) (n : ℤ) k x = 0) (y : W) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) k (prod (𝕜 := R) (-1) x y) =
      Parity.koszulSign R p q • prod (𝕜 := R) (-1) x (prod (𝕜 := R) (n : ℤ) k y) +
        prod (𝕜 := R) (n - 1 : ℤ) (prod (𝕜 := R) 0 k x) y := by
  have e := borcherds_comm (𝕜 := R) y (n : ℤ) (-1) hk hx
  rw [finiteSum_eq_single 0 fun j hj => by rw [h1 j hj, map_zero, LinearMap.zero_apply, smul_zero],
    genChoose_zero_right, one_smul, Nat.cast_zero, sub_zero, sub_eq_iff_eq_add] at e
  rw [e, add_comm]
  rfl

end Symmetry

namespace LinearOPE

variable {G W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- The sum of two commuting families with the same parities and the same linear part. -/
theorem HasOPE.add {D D₁ D₂ : LinearOPE R G} {φ ψ : G → W} (h₁ : HasOPE D₁ φ) (h₂ : HasOPE D₂ ψ)
    (hp₁ : D₁.par = D.par) (hp₂ : D₂.par = D.par) (hl₁ : D₁.lin = D.lin) (hl₂ : D₂.lin = D.lin)
    (hs : ∀ a b, D.simple a b = D₁.simple a b + D₂.simple a b)
    (hd : ∀ a b, D.double a b = D₁.double a b + D₂.double a b)
    (hcomm : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ a) (ψ b) = 0) : HasOPE D fun a => φ a + ψ a := by
  have hcomm' : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (ψ b) (φ a) = 0 := fun a b n =>
    super_prod_nonneg_symm (h₁.homog a) (h₂.homog b) (hcomm a b) n
  have key : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ a + ψ a) (φ b + ψ b) =
      prod (𝕜 := R) (n : ℤ) (φ a) (φ b) + prod (𝕜 := R) (n : ℤ) (ψ a) (ψ b) := fun a b n => by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomm, hcomm', add_zero, zero_add]
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ?_, fun a b n hn => ?_⟩
  · rw [map_add, ← hp₁, h₁.homog, hp₁, ← hp₂, h₂.homog]
  · have e := key a b 0
    rw [Nat.cast_zero, h₁.zero, h₂.zero, hl₁, hl₂] at e
    rw [e, hs, linComb_add, add_smul]
    abel
  · have e := key a b 1
    rw [Nat.cast_one, h₁.one, h₂.one] at e
    rw [e, hd, add_smul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
    rw [key, h₁.ge_two a b _ hn, h₂.ge_two a b _ hn, add_zero]

/-! ### Commutants -/

variable (R) in
/-- The vectors that commute with a family of homogeneous vectors. -/
def commutant {p : G → Parity} {φ : G → W} (hφ : ∀ a, proj (𝕜 := R) (p a) (φ a) = φ a) :
    VertexSubalgebra R W :=
  commutantSubalgebra R (insert 0 (Set.range φ)) fun q w hw => by
    rcases hw with rfl | ⟨a, rfl⟩
    · rw [map_zero]; exact Set.mem_insert _ _
    · by_cases e : q = p a
      · rw [e, hφ]; exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
      · rw [proj_eq_zero_of_homog e (hφ a)]; exact Set.mem_insert _ _

/-- A vector belongs to the commutant of the vectors `φ a` if and only if all products `(φ a)₍ₘ₎w`, `m ≥ 0`, vanish.
-/
theorem mem_commutant {p : G → Parity} {φ : G → W} {hφ : ∀ a, proj (𝕜 := R) (p a) (φ a) = φ a} {w : W} :
    w ∈ (commutant R hφ).carrier ↔ ∀ a (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ a) w = 0 := by
  constructor
  · exact fun h a n => h _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩) n
  · rintro h _ (rfl | ⟨a, rfl⟩) n
    · rw [map_zero, LinearMap.zero_apply]
    · exact h a n

/-- A vector commutes with homogeneous vectors `ψ a`, if and only if its image under an injective homomorphism commutes
with their images `φ a`. -/
theorem mem_commutant_of_injective {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
    {i : VertexAlgHom R V W} (hi : Function.Injective i) {p p' : G → Parity} {φ : G → W} {ψ : G → V}
    (hφ : ∀ a, proj (𝕜 := R) (p a) (φ a) = φ a) (hψ : ∀ a, proj (𝕜 := R) (p' a) (ψ a) = ψ a) (h : ∀ a, i (ψ a) = φ a)
    {y : V} : y ∈ (commutant R hψ).carrier ↔ i y ∈ (commutant R hφ).carrier := by
  rw [mem_commutant, mem_commutant]
  refine forall_congr' fun a => forall_congr' fun n => ?_
  rw [← h, ← i.map_prod]
  exact (map_eq_zero_iff i hi).symm

/-- The commutant of the generators is the commutant of the image of `Voa D`. -/
theorem mem_commutant_iff_lift {D : LinearOPE R G} {φ : G → W} (h : HasOPE D φ) {w : W} :
    w ∈ (commutant R h.homog).carrier ↔ ∀ (v : D.Voa) (n : ℕ), prod (𝕜 := R) (n : ℤ) (h.lift v) w = 0 := by
  rw [mem_commutant]
  refine ⟨fun hw v n => ?_, fun hw a n => by rw [← h.lift_gen]; exact hw _ n⟩
  have key : ∀ (l : List (G × ℤ)) (n : ℕ), prod (𝕜 := R) (n : ℤ) (h.lift (Voa.word D l)) w = 0 := by
    intro l
    induction l with
    | nil =>
      intro n
      rw [Voa.word_nil, ← Voa.vac_eq, VertexAlgHom.map_vac, vac_prod_ne _ _ (by omega)]
    | cons x l ih =>
      intro n
      have h1 : proj (𝕜 := R) (Voa.wordPar D l) (h.lift (Voa.word D l)) = h.lift (Voa.word D l) := by
        rw [← VertexAlgHom.map_proj, Voa.word_homog]
      rw [Voa.word_cons, ← Voa.prod_gen, VertexAlgHom.map_prod, h.lift_gen,
        borcherds_iterate (𝕜 := R) _ _ _ (h.homog _) h1]
      refine finiteSum_eq_zero fun j => ?_
      rw [← Nat.cast_add, ih, hw, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
  have hv : v ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
    Voa.span_word D ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨l, -, rfl⟩ := hx; exact key l n
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]

end LinearOPE

/-! ### Currents of `gl(I)` -/

section Gl

variable {I : Type*} [DecidableEq I] {p : I → Parity} {W : Type*} [AddCommGroup W] [Module R W]
  [VertexSuperAlgebra R W]

/-- The currents of a block. -/
theorem LinearOPE.HasOPE.restrict {I' : Type*} [DecidableEq I'] {α β : R} {φ : I × I → W} (h : HasOPE (glOPE p α β) φ)
    {e : I' → I} (he : Function.Injective e) :
    HasOPE (glOPE (p ∘ e) α β) fun x => φ (e x.1, e x.2) where
  homog x := h.homog (e x.1, e x.2)
  zero x y := by
    rw [h.zero]
    change Finsupp.linearCombination R φ (glBracket p _ _) + _ =
      Finsupp.linearCombination R _ (glBracket (p ∘ e) x y) + _
    rw [linComb_glBracket, linComb_glBracket]
    simp only [he.eq_iff, Function.comp_apply]
    rfl
  one x y := by
    rw [h.one]
    simp only [glOPE, strForm, strace, he.eq_iff, Function.comp_apply]
  ge_two x y n hn := h.ge_two _ _ n hn

variable [Fintype I]

variable (R) in
/-- The superdimension: the number of the even indices minus the number of the odd ones, as an element of `R`. -/
def sdim (p : I → Parity) : R := ∑ i, sgn R (p i)

/-- **The affine vertex superalgebra `V^Ψ(gl(I))`.** The currents have the form
`κ(x, y) = (Ψ - sdim p) str(xy) + str(x) str(y)`, and `2κ` plus the Killing form is `2Ψ str(xy)`. So the Sugawara vector
exists if `Ψ` is a unit, and `Ψ = 0` is the critical level. The normalization is that of Gaiotto and Rapčák,
arXiv:1703.00982, A.5. -/
abbrev VGl (p : I → Parity) (Ψ : R) : Type _ := AffineGl p (Ψ - sdim R p) 1

end Gl

/-! ### Sets of indices -/

section Count

variable {I I' : Type*} [Fintype I] [Fintype I'] {p : I → Parity} {p' : I' → Parity}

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

end VertexAlgebraTools
