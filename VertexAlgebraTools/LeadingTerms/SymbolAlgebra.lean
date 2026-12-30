module

public import VertexAlgebraTools.LeadingTerms.Ranks
public import VertexAlgebraTools.OperatorProducts.Commutants

import Mathlib.Tactic.Module

/-!
# The algebra of symbols and its derivations

For generators `a` of the parities `par a` let `commOPE R par` be the list of operator products without singular
terms. Its vertex superalgebra `SymbolAlgebra R par` consists of the polynomials in the supercommuting variables
`a₍ₘ₎`, `m < 0`. All products `x₍ₙ₎y` with `n ≥ 0` vanish (`prod_nonneg_eq_zero`). The symbols of the vectors in the
vertex superalgebra of a list of operator products belong to this algebra. We call the generators letters. A linear
map `A` of the span of the letters is given by the images `A a = ∑_c A_ac c` of the letters.

* `IsDerivation D π Q`: the operator `Q` on `Voa D` annihilates the vacuum, and its supercommutator with `a₍ₘ₎` is
  `(Qa)₍ₘ₎`. For example, the zero mode of a vector of the parity `π` has this property.
* `letterDer par π A`: the derivation of the algebra of symbols that extends a linear map `A` of the letters of the
  parity `π` (`isDerivation_letterDer`, `letterDer_gen`, `letterDer_op`).
* `letterHom A`: the homomorphism of algebras of symbols that extends an even linear map `A` of the letters
  (`letterHom_gen`, `letterHom_op`).

*Construction of the derivation.* The modes `a₍ₘ₎` act on `V ⊕ V`, `V = SymbolAlgebra R par`, by
`(u, w) ↦ (a₍ₘ₎u, (Aa)₍ₘ₎u + (-1)^{π|a|} a₍ₘ₎w)`. These operators supercommute, and those with `m ≥ 0` annihilate the
vector `(|0⟩, 0)`. So there is a linear map `V → V ⊕ V` that commutes with the modes and maps the vacuum to
`(|0⟩, 0)` (`Voa.orbitMap`). Its first component is the identity, and the second component is the derivation.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

namespace LinearOPE

variable {R G G' : Type*} [CommRing R]

/-! ### The algebra of symbols -/

/-- The list of operator products without singular terms, for generators of the parities `par`. -/
def commOPE (R : Type*) [CommRing R] (par : G → Parity) : LinearOPE R G where
  par := par
  lin _ _ := 0
  simple _ _ := 0
  double _ _ := 0
  lin_par _ _ _ h := by simp at h
  simple_par _ _ _ := rfl
  double_par _ _ _ := rfl

/-- The operator products without singular terms satisfy the Jacobi identity. -/
theorem commOPE_isLie (par : G → Parity) : IsLie (commOPE R par) where
  lin_skew _ _ := (smul_zero _).symm
  simple_skew _ _ := (mul_zero _).symm
  double_symm _ _ := (mul_zero _).symm
  lin_jacobi _ _ _ := by simp [commOPE]
  simple_jacobi _ _ _ := by simp [commOPE]
  double_inv _ _ _ := by simp [commOPE]

/-- Every function is a rank for the operator products without singular terms. -/
theorem commOPE_isRank (par : G → Parity) (ρ : G → ℕ) : IsRank (commOPE R par) ρ where
  lin _ _ _ h := by simp [commOPE] at h
  const _ _ h := h.elim (fun h => absurd rfl h) fun h => absurd rfl h

/-- **The algebra of symbols**: the polynomials in the supercommuting variables `a₍ₘ₎`, `m < 0`, where `a` is a
generator of the parity `par a`. It is a vertex superalgebra in which all products `x₍ₙ₎y` with `n ≥ 0` vanish. -/
abbrev SymbolAlgebra (R : Type*) [CommRing R] [Algebra ℚ R] (par : G → Parity) : Type _ := (commOPE R par).Voa

variable [Algebra ℚ R]

section Comm

variable {par : G → Parity}

/-- **All products `x₍ₙ₎y` with `n ≥ 0` vanish in the algebra of symbols.** -/
theorem prod_nonneg_eq_zero (x y : SymbolAlgebra R par) {n : ℤ} (hn : 0 ≤ n) : prod (𝕜 := R) n x y = 0 := by
  have h1 : ∀ v : SymbolAlgebra R par, v ∈ rankLT (commOPE R par) (fun _ => 0) 1 := fun v => by
    have hv : v ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word (commOPE R par) l} :=
      (Voa.span_word _).ge Submodule.mem_top
    refine Submodule.span_mono ?_ hv
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, hl, by simp [wordRank], rfl⟩
  have h := prod_nonneg_mem_rankLT (commOPE_isRank par fun _ => 0) (k := 0) (l := 0) (h1 x) (h1 y) hn
  rwa [rankLT_zero, Submodule.mem_bot] at h

/-- The modes of homogeneous vectors supercommute in the algebra of symbols. -/
private theorem symbol_modes_comm {p q : Parity} {x y : SymbolAlgebra R par} (hx : proj (𝕜 := R) p x = x)
    (hy : proj (𝕜 := R) q y = y) (m n : ℤ) (v : SymbolAlgebra R par) :
    prod (𝕜 := R) m x (prod (𝕜 := R) n y v) =
      Parity.koszulSign R p q • prod (𝕜 := R) n y (prod (𝕜 := R) m x v) :=
  super_modes_comm hx hy (fun k => prod_nonneg_eq_zero x y (Int.natCast_nonneg k)) m n v

/-- A linear combination of generators of the same parity is homogeneous. -/
private theorem linComb_homog {D : LinearOPE R G} {p : Parity} {l : G →₀ R} (hl : ∀ c ∈ l.support, D.par c = p) :
    proj (𝕜 := R) p (Finsupp.linearCombination R (Voa.gen D) l) = Finsupp.linearCombination R (Voa.gen D) l := by
  rw [map_linComb, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun c hc => by rw [← hl c hc, Voa.gen_homog]

end Comm

/-! ### Derivations -/

/-- An operator `Q` on `Voa D` is a **derivation** of the parity `π` if it annihilates the vacuum and if the
supercommutator of `Q` with an operator `a₍ₘ₎` is `(Qa)₍ₘ₎`. -/
structure IsDerivation (D : LinearOPE R G) (π : Parity) (Q : Module.End R D.Voa) : Prop where
  /-- The vacuum is annihilated. -/
  vac : Q (Voa.vac D) = 0
  /-- The commutation relations with the operators of the generators. -/
  op : ∀ (a : G) (m : ℤ) (v : D.Voa), Q (Voa.op D a m v) =
    prod (𝕜 := R) m (Q (Voa.gen D a)) v + Parity.koszulSign R π (D.par a) • Voa.op D a m (Q v)

variable {D : LinearOPE R G}

namespace IsDerivation

variable {π : Parity} {Q : Module.End R D.Voa}

/-- A derivation, applied to a mode of a linear combination of generators of the same parity. -/
theorem linComb (hQ : IsDerivation D π Q) {p : Parity} {l : G →₀ R} (hl : ∀ c ∈ l.support, D.par c = p) (m : ℤ)
    (v : D.Voa) : Q (prod (𝕜 := R) m (Finsupp.linearCombination R (Voa.gen D) l) v) =
      prod (𝕜 := R) m (Q (Finsupp.linearCombination R (Voa.gen D) l)) v +
        Parity.koszulSign R π p • prod (𝕜 := R) m (Finsupp.linearCombination R (Voa.gen D) l) (Q v) := by
  have h : Finsupp.linearCombination R (Voa.gen D) l ∈ LinearMap.eqLocus (Q ∘ₗ (prod (𝕜 := R) (V := D.Voa) m).flip v)
      ((prod (𝕜 := R) (V := D.Voa) m).flip v ∘ₗ Q +
        Parity.koszulSign R π p • (prod (𝕜 := R) (V := D.Voa) m).flip (Q v)) := by
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ ?_
    rw [LinearMap.mem_eqLocus, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply, Voa.prod_gen, hQ.op,
      hl c (Finsupp.mem_support_iff.mpr hc), Voa.prod_gen]
  rwa [LinearMap.mem_eqLocus, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply] at h

/-- A derivation does not raise the rank, if it does not raise the ranks of the generators. -/
theorem mem_rankLT {ρ : G → ℕ} (hρ : IsRank D ρ) (hQ : IsDerivation D π Q)
    (h : ∀ a, Q (Voa.gen D a) ∈ rankLT D ρ (ρ a + 1)) {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D ρ k) :
    Q v ∈ rankLT D ρ k := by
  have key : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) → Q (Voa.word D l) ∈ rankLT D ρ (wordRank ρ l + 1) := by
    intro l
    induction l with
    | nil => intro _; rw [Voa.word_nil, hQ.vac]; exact zero_mem _
    | cons x l ih =>
      intro hl
      have hl' : ∀ y ∈ l, y.2 < 0 := fun y hy => hl y (by simp [hy])
      rw [Voa.word_cons, hQ.op, wordRank_cons]
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · exact rankLT_mono (by omega) (prod_mem_rankLT hρ (l := wordRank ρ l) (h x.1)
          (word_mem_rankLT hl' (Nat.lt_succ_self _)) x.2)
      · exact rankLT_mono (by omega) (creation_mem_rankLT x.1 (hl x (by simp)) (ih hl'))
  refine (Submodule.span_le (p := (rankLT D ρ k).comap Q)).mpr ?_ hv
  rintro _ ⟨l, hl, hk, rfl⟩
  exact rankLT_mono hk (key l hl)

end IsDerivation

/-! ### Linear maps of the letters -/

section Letters

variable {par : G → Parity} {π : Parity} {A : G → G →₀ R}

variable (par π A) in
/-- The action of the mode `a₍ₘ₎` on pairs of vectors: `(u, w) ↦ (a₍ₘ₎u, (Aa)₍ₘ₎u + (-1)^{π|a|} a₍ₘ₎w)`. -/
private def pairMode (a : G) (m : ℤ) : Module.End R (SymbolAlgebra R par × SymbolAlgebra R par) :=
  (Voa.op (commOPE R par) a m ∘ₗ LinearMap.fst R _ _).prod
    (prod (𝕜 := R) m (Finsupp.linearCombination R (Voa.gen (commOPE R par)) (A a)) ∘ₗ LinearMap.fst R _ _ +
      Parity.koszulSign R π (par a) • Voa.op (commOPE R par) a m ∘ₗ LinearMap.snd R _ _)

private theorem pairMode_apply (a : G) (m : ℤ) (x : SymbolAlgebra R par × SymbolAlgebra R par) :
    pairMode par π A a m x = (Voa.op (commOPE R par) a m x.1,
      prod (𝕜 := R) m (Finsupp.linearCombination R (Voa.gen (commOPE R par)) (A a)) x.1 +
        Parity.koszulSign R π (par a) • Voa.op (commOPE R par) a m x.2) := rfl

variable (hA : ∀ a, ∀ c ∈ (A a).support, par c = par a + π)
include hA

/-- These operators satisfy the relations of the modes. -/
private theorem pairMode_satisfies : ModeAlg.Satisfies (commOPE R par) (pairMode par π A) := by
  intro a b m n
  have hc : (commOPE R par).const a b m n = 0 := by simp [LinearOPE.const, commOPE]
  rw [hc, map_zero, add_zero, show (commOPE R par).lin a b = 0 from rfl, map_zero, add_zero]
  refine LinearMap.ext fun x => ?_
  have hga := Voa.gen_homog (commOPE R par) a
  have hgb := Voa.gen_homog (commOPE R par) b
  have hfa : proj (𝕜 := R) (par a + π) (Finsupp.linearCombination R (Voa.gen (commOPE R par)) (A a)) = _ :=
    linComb_homog (hA a)
  have hfb : proj (𝕜 := R) (par b + π) (Finsupp.linearCombination R (Voa.gen (commOPE R par)) (A b)) = _ :=
    linComb_homog (hA b)
  rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, pairMode_apply, pairMode_apply, pairMode_apply,
    pairMode_apply]
  simp only [← Voa.prod_gen]
  refine Prod.ext (symbol_modes_comm hga hgb m n x.1) ?_
  change _ = Parity.koszulSign R (par a) (par b) • _
  have h1 := symbol_modes_comm hfa hgb m n x.1
  have h2 := symbol_modes_comm hga hfb m n x.1
  have h3 := symbol_modes_comm hga hgb m n x.2
  simp only [map_add, map_smul, h1, h2, h3, smul_add, smul_smul]
  have e1 : Parity.koszulSign R (par a + π) (par b) =
      Parity.koszulSign R (par a) (par b) * Parity.koszulSign R π (par b) := Parity.koszulSign_add_left _ _ _ _
  have e2 : Parity.koszulSign R π (par a) * Parity.koszulSign R (par a) (par b + π) =
      Parity.koszulSign R (par a) (par b) := by
    rw [Parity.koszulSign_add_right, Parity.koszulSign_comm R (par a) π, mul_left_comm, Parity.koszulSign_mul_self,
      mul_one]
  rw [show (commOPE R par).par a = par a from rfl, show (commOPE R par).par b = par b from rfl, e1, e2]
  module

/-- The linear map from the algebra of symbols to the pairs that commutes with the modes and maps the vacuum to
`(|0⟩, 0)`. -/
private def pairLift : SymbolAlgebra R par →ₗ[R] SymbolAlgebra R par × SymbolAlgebra R par :=
  Voa.orbitMap (pairMode_satisfies hA) (v₀ := (Voa.vac _, 0)) fun a m hm => by
    rw [pairMode_apply, Voa.op_vac _ a hm, map_zero, smul_zero, add_zero, ← Voa.vac_eq, prod_vac_nonneg _ _ hm]
    rfl

private theorem pairLift_op (a : G) (m : ℤ) (v : SymbolAlgebra R par) :
    pairLift hA (Voa.op (commOPE R par) a m v) = pairMode par π A a m (pairLift hA v) := Voa.orbitMap_op _ _ a m v

private theorem pairLift_vac : pairLift hA (Voa.vac (commOPE R par)) = (Voa.vac (commOPE R par), 0) :=
  Voa.orbitMap_vac _ _

private theorem pairLift_fst (v : SymbolAlgebra R par) : (pairLift hA v).1 = v := by
  refine Voa.linearMap_ext (f := LinearMap.fst R _ _ ∘ₗ pairLift hA) (g := LinearMap.id)
    (congrArg Prod.fst (pairLift_vac hA)) (fun a m v _ hv => ?_) v
  change (pairLift hA (Voa.op _ a m v)).1 = Voa.op _ a m v
  rw [pairLift_op, pairMode_apply]
  exact congrArg _ hv

omit hA in
open Classical in
variable (par π A) in
/-- **Derivations of the algebra of symbols.** Let `A` be a linear map of the letters of the parity `π`, given by the
images `A a = ∑_c A_ac c` of the generators. This is the derivation with the value `∑_c A_ac c` on the generator `a`.
(It is zero if `A` does not have the parity `π`.) -/
@[no_expose] def letterDer : Module.End R (SymbolAlgebra R par) :=
  if hA : ∀ a, ∀ c ∈ (A a).support, par c = par a + π then LinearMap.snd R _ _ ∘ₗ pairLift hA else 0

private theorem letterDer_apply (v : SymbolAlgebra R par) : letterDer par π A v = (pairLift hA v).2 := by
  rw [letterDer, dite_eq_left hA]; rfl

/-- The derivation `letterDer par π A` on the modes of the generators. -/
theorem letterDer_op (a : G) (m : ℤ) (v : SymbolAlgebra R par) :
    letterDer par π A (Voa.op (commOPE R par) a m v) =
      prod (𝕜 := R) m (Finsupp.linearCombination R (Voa.gen (commOPE R par)) (A a)) v +
        Parity.koszulSign R π (par a) • Voa.op (commOPE R par) a m (letterDer par π A v) := by
  rw [letterDer_apply hA, letterDer_apply hA, pairLift_op, pairMode_apply, pairLift_fst]

private theorem letterDer_vac : letterDer par π A (Voa.vac (commOPE R par)) = 0 := by
  rw [letterDer_apply hA, pairLift_vac]

/-- The value of `letterDer par π A` on a generator. -/
theorem letterDer_gen (a : G) :
    letterDer par π A (Voa.gen _ a) = Finsupp.linearCombination R (Voa.gen (commOPE R par)) (A a) := by
  rw [Voa.gen, letterDer_op hA, letterDer_vac hA, map_zero, smul_zero, add_zero, ← Voa.vac_eq, prod_vac_neg_one]

/-- **`letterDer par π A` is a derivation.** -/
theorem isDerivation_letterDer : IsDerivation (commOPE R par) π (letterDer par π A) where
  vac := letterDer_vac hA
  op a m v := by rw [letterDer_gen hA, letterDer_op hA]; rfl

/-- The value of `letterDer par π A` on a linear combination of generators. -/
theorem letterDer_linComb (l : G →₀ R) :
    letterDer par π A (Finsupp.linearCombination R (Voa.gen (commOPE R par)) l) =
      Finsupp.linearCombination R (Voa.gen (commOPE R par)) (Finsupp.linearCombination R A l) := by
  rw [map_linComb, map_linComb]
  exact congrArg (Finsupp.linearCombination R · l) (funext fun a => letterDer_gen hA a)

end Letters

/-! ### Linear substitutions -/

section Substitution

variable {par : G → Parity} {par' : G' → Parity} {A : G → G' →₀ R} (hA : ∀ a, ∀ c ∈ (A a).support, par' c = par a)
include hA

/-- The images of the generators under a linear substitution have regular operator products. -/
theorem hasOPE_letters : HasOPE (commOPE R par)
    fun a => Finsupp.linearCombination R (Voa.gen (commOPE R par')) (A a) where
  homog a := linComb_homog (hA a)
  zero a b := by
    rw [prod_nonneg_eq_zero _ _ le_rfl]
    change 0 = Finsupp.linearCombination R _ 0 + (0 : R) • _
    rw [map_zero, zero_smul, add_zero]
  one a b := by
    rw [prod_nonneg_eq_zero _ _ zero_le_one]
    exact (zero_smul R _).symm
  ge_two a b n hn := prod_nonneg_eq_zero _ _ (by omega)

omit hA in
variable (A) in
/-- **Linear substitutions of the letters**: the homomorphism of the algebras of symbols that maps the generator `a` to
`∑_c A_ac c`. -/
def letterHom (hA : ∀ a, ∀ c ∈ (A a).support, par' c = par a) :
    VertexAlgHom R (SymbolAlgebra R par) (SymbolAlgebra R par') := (hasOPE_letters hA).lift

/-- The value of `letterHom A` on a generator. -/
theorem letterHom_gen (a : G) :
    letterHom A hA (Voa.gen _ a) = Finsupp.linearCombination R (Voa.gen (commOPE R par')) (A a) := HasOPE.lift_gen _ a

/-- The homomorphism `letterHom A` on the modes of the generators. -/
theorem letterHom_op (a : G) (m : ℤ) (v : SymbolAlgebra R par) : letterHom A hA (Voa.op _ a m v) =
    prod (𝕜 := R) m (Finsupp.linearCombination R (Voa.gen (commOPE R par')) (A a)) (letterHom A hA v) := by
  rw [← Voa.prod_gen, VertexAlgHom.map_prod, letterHom_gen]

/-- The value of `letterHom A` on a linear combination of generators. -/
theorem letterHom_linComb (l : G →₀ R) : letterHom A hA (Finsupp.linearCombination R (Voa.gen (commOPE R par)) l) =
    Finsupp.linearCombination R (Voa.gen (commOPE R par')) (Finsupp.linearCombination R A l) := by
  rw [map_linComb, map_linComb]
  exact congrArg (Finsupp.linearCombination R · l) (funext fun a => letterHom_gen hA a)

end Substitution

end LinearOPE

end VertexAlgebraTools
