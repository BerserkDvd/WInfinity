module

public import VertexAlgebraTools.IndexCalculus.Products
public import W1Infinity.BRST.Lines
public import W1Infinity.BRST.MatterFormulas

import VertexAlgebraTools.IndexCalculus.Weights
import Mathlib.Tactic.Ring

/-!
# The coset for `N = M`: the elements `J`, `T`, `V`

Let `A_ab` be the currents of `𝔤𝔩(N|L)` of the level `Ψ`, and let `Sb` be the algebra of the pairs `y_a`, `x_a`, which
are symplectic bosons for the even and fermions for the odd indices `a`. The coset for `N = M` consists of the vectors
of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` that are annihilated by the modes `D_ab₍ₘ₎`, `m ≥ 0`, of the total currents
`D_ab = A_ab + y_a x_b` (`cornerCoset`). This file proves that the explicit elements `J`, `T`, `V` belong to the coset,
and that they have the conformal weights one, two and three:

* `cosetJ_mem`, `cosetT_mem`, `cosetV_mem`: the elements lie in the coset;
* `cosetJ_wt`, `cosetT_wt`, `cosetV_wt`: their weights. The function `matterWt` counts weights in units of `1/2`,
  because the pairs `y_a`, `x_a` have the weight `1/2`.

*Proof.* `matterSig` is the signature of the currents `A_ab` and the pairs `y_a`, `x_a` for the calculus for operator
products. The coefficients are polynomials in the level and the superdimension. Every system of currents and pairs in a
vertex superalgebra is a realization of this signature (`matterReal`; `models_matter` is a more general statement for
systems with other fields). The calculus shows by a computation that the products `D_ab₍ₘ₎J`, `D_ab₍ₘ₎T`, `D_ab₍ₘ₎V`,
`m ≥ 0`, are zero. The result holds for every system of currents and pairs and for every `Ψ` (`total_J`, `total_T`,
`total_V`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly
open scoped TensorProduct

namespace MatterFields

/-! ### Currents and pairs in a signature -/

section Models

variable {K 𝕀 I : Type*}

/-- The names of the currents `A_ab` and of the pairs `x_a`, `y_a`, if they have the types `tA`, `tx`, `ty`. The index
`a` has the value `e a`. -/
def matterLab (tA ty tx : ℕ) (e : I → 𝕀) : (I × I) ⊕ (I ⊕ I) → Name 𝕀 :=
  Sum.elim (fun x => (tA, .idx (e x.1), .idx (e x.2)))
    (Sum.elim (fun a => (tx, .none, .idx (e a))) fun a => (ty, .idx (e a), .none))

variable [CommRing K] [DecidableEq 𝕀] [Fintype I] [DecidableEq I]

/-- The operator products of the currents of `𝔤𝔩(I)` of the level `Ψ` and of the pairs. -/
def matterOPE (p : I → Parity) (Ψ : K) : LinearOPE K ((I × I) ⊕ (I ⊕ I)) :=
  (glOPE p (Ψ - sdim K p) 1).sum (pairOPE K p)

/-- **Currents and pairs in a signature `S`.** The currents and the pairs have the types `tA`, `ty`, `tx`, and their
indices have the sort `s`. The hypotheses say that the entries of `S` for these types are the ones of currents of the
level `Ψ` and of free pairs. -/
theorem models_matter {S : Sig} {so : 𝕀 → ℕ} {pa : 𝕀 → Bool} {val : ℕ → K} {p : I → Parity} {Ψ : K} {e : I → 𝕀}
    (he : Function.Injective e) (hp : ∀ a, p a = toPar (pa (e a))) {tA ty tx s : ℕ} (hs : s ≠ 0) {κ : Poly}
    (hκ : ev val κ = Ψ - sdim K p) (hA : S.ope0 tA tA = glPole (fun _ _ => tA) s s s s)
    (hxy : S.ope0 tx ty = xyPole 0 s) (hyx : S.ope0 ty tx = yxPole 0 s)
    (h0 : ∀ q ∈ [(tA, ty), (tA, tx), (ty, tA), (tx, tA), (ty, ty), (tx, tx)], S.ope0 q.1 q.2 = [])
    (hA' : S.ope1 tA tA = glForm κ s s s s)
    (h1 : ∀ t ∈ [tA, ty, tx], ∀ u ∈ [ty, tx], S.ope1 t u = [] ∧ S.ope1 u t = [])
    (h2 : S.od tA = false ∧ S.od ty = false ∧ S.od tx = false) :
    Models S (matterOPE p Ψ) so pa val (matterLab tA ty tx e) := by
  have he' : Function.Injective fun a => Ix.idx (e a) := fun _ _ h => he (Ix.idx.inj h)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h0 h1
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h0
  refine (models_gl he' hp (s := fun _ => s) (fun _ h => absurd h hs) (ty := fun _ _ => tA) hκ (fun _ _ _ _ => hA)
    (fun _ _ _ _ => hA') fun _ _ => h2.1).sum
    (models_pair (l := fun _ => .none) (r := fun a => .idx (e a)) (fun _ _ _ h => he' h)
      (fun a => (hp a).trans (congrArg toPar (Bool.false_xor _).symm)) (s₁ := fun _ => 0) (s₂ := fun _ => s)
      (fun _ _ => rfl) (fun _ h => absurd h hs) (tx := fun _ => tx) (ty := fun _ => ty)
      (fun _ _ => hxy.trans (ite_eq_left ⟨rfl, rfl⟩).symm) (fun _ _ => hyx.trans (ite_eq_left ⟨rfl, rfl⟩).symm)
      (fun _ _ => ⟨h8, h7⟩) (fun _ _ => by simp [h1]) fun _ => ⟨h2.2.2, h2.2.1⟩) ?_
  rintro x (y | y)
  exacts [⟨h4, h6, h1.1.2.1, h1.1.2.2⟩, ⟨h3, h5, h1.1.1.1, h1.1.1.2⟩]

end Models

/-! ### The system of currents and pairs with one sort of indices -/

/-- The signature of the currents `A_ab` (type 1) and the pairs `y_a` (type 2), `x_a` (type 3). The coefficients are
polynomials in the level `Ψ` and the superdimension `d`. Types that are not used have indices of the sort `2`, which
does not exist. -/
def matterSig : Sig where
  ls t := [2, 1, 1, 0].getD t 2
  rs t := [2, 1, 0, 1].getD t 2
  od _ := false
  hw t := if t = 1 then 2 else 1
  ope0 t u :=
    if t = 1 ∧ u = 1 then glPole (fun _ _ => 1) 1 1 1 1
    else if t = 3 ∧ u = 2 then xyPole 0 1 else if t = 2 ∧ u = 3 then yxPole 0 1 else []
  ope1 t u := if t = 1 ∧ u = 1 then glForm (pΨ - pd) 1 1 1 1 else []
  dv s := if s = 1 then pd else []

/-- The operator products in `matterSig` respect the sorts of the labels and the conformal weights. -/
theorem matterSig_wf : matterSig.WF :=
  Sig.WF.of_types [1, 2, 3] (fun t u h => by constructor <;> simp only [matterSig] <;> split_ifs <;> simp_all) rfl

section System

variable {K W I : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
  [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K} {φ : (I × I) ⊕ (I ⊕ I) → W}

/-- The current or the field of the pairs with the given indices: `A_ab` if there are two indices, `y_a` if there is
only the left one, and `x_a` if there is only the right one. The indices are renamed by `e`. -/
def matterField {𝕀 : Type*} (φ : (I × I) ⊕ (I ⊕ I) → W) (e : I ≃ 𝕀) : Ix 𝕀 → Ix 𝕀 → W
  | .idx i, .idx j => φ (.inl (e.symm i, e.symm j))
  | .idx i, _ => φ (.inr (.inr (e.symm i)))
  | _, .idx i => φ (.inr (.inl (e.symm i)))
  | _, _ => 0

/-- **Every family of currents and pairs is a realization of `matterSig`.** -/
def matterReal (h : HasOPE (matterOPE p Ψ) φ) : Realization matterSig K W I :=
  Realization.ofHasOPE (so := fun _ => 1) (pa := pab p) (val := vals Ψ (sdim K p))
    (models_matter (e := id) Function.injective_id (fun a => (toPar_pab p a).symm) (tA := 1) (ty := 2) (tx := 3)
      one_ne_zero (by rw [ev_hSub, ev_pΨ, ev_pd]) rfl rfl rfl (by simp [matterSig]) rfl (by simp [matterSig])
      ⟨rfl, rfl, rfl⟩)
    (fun _ => matterField φ (Equiv.refl I)) (by rintro (x | a | a) <;> rfl)
    (fun t a b ha hb => by
      match t with
      | 1 =>
        obtain ⟨i, rfl, -⟩ := ha; obtain ⟨j, rfl, -⟩ := hb
        exact ⟨.inl (i, j), rfl⟩
      | 2 =>
        obtain ⟨i, rfl, -⟩ := ha; obtain rfl : b = .none := hb
        exact ⟨.inr (.inr i), rfl⟩
      | 3 =>
        obtain rfl : a = .none := ha; obtain ⟨i, rfl, -⟩ := hb
        exact ⟨.inr (.inl i), rfl⟩
      | 0 | n + 4 => obtain ⟨i, -, h⟩ := ha; exact absurd (show (1 : ℕ) = 2 from h) (by decide))
    (fun s => by
      change ev (vals Ψ (sdim K p)) (if s = 1 then pd else []) = _
      split_ifs with hs
      · subst hs
        simp only [ev_pd, sdim_pab, Finset.filter_true]
      · simp [Ne.symm hs])
    h

/-- The fields of the types 1, 2, 3 in this realization are the currents and the pairs. -/
theorem isMatter_matterReal (h : HasOPE (matterOPE p Ψ) φ) :
    IsMatter (matterReal h) 1 2 3 1 id p (fun x => φ (.inl x)) fun a => φ (.inr a) where
  sum F := by
    change ∑ i with 1 = 1, F i = _
    simp only [Finset.filter_true, id]
  so _ := rfl
  pa a := (toPar_pab p a).symm
  curr _ _ := rfl
  y _ := rfl
  x _ := rfl

end System

/-! ### The total currents annihilate the elements -/

section Commutant

/-- The formula for the total current `A_ab + y_a x_b`. The free labels `2`, `3` stand for `a`, `b`. -/
private def totalFormula : Expr := .gen 1 2 3 + .mul (-1) (.gen 2 2 0) (.gen 3 0 3)

private theorem regular_J :
    Expr.isRegular matterSig [(2, 1), (3, 1)] totalFormula (matterJFormula (.gen 1 2 3 1)) = true := by
  decide +kernel

private theorem regular_T :
    Expr.isRegular matterSig [(2, 1), (3, 1)] totalFormula (matterTFormula (.gen 1 2 3 1) pd) = true := by
  decide +kernel

private theorem regular_V :
    Expr.isRegular matterSig [(2, 1), (3, 1)] totalFormula (matterVFormula (.gen 1 2 3 1) pd) = true := by
  decide +kernel

variable {K W I : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
  [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K} {φ : (I × I) ⊕ (I ⊕ I) → W} (h : HasOPE (matterOPE p Ψ) φ)

include h

/-- if a formula passes the test, the total current `A_ab + y_a x_b` annihilates its value -/
private theorem total_prod (a b : I) (m : ℕ) {e : Expr}
    (he : Expr.isRegular matterSig [(2, 1), (3, 1)] totalFormula e = true) :
    prod (𝕜 := K) (m : ℤ) (φ (.inl (a, b)) + prod (𝕜 := K) (-1) (φ (.inr (.inr a))) (φ (.inr (.inl b))))
      (e.val (matterReal h) (args (.idx a) (.idx b) .none .none)) = 0 :=
  Expr.prod_eq_zero (matterReal h) matterSig_wf (fits_two a b) he m

/-- **The total currents annihilate `J`.** -/
theorem total_J (a b : I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (φ (.inl (a, b)) + prod (𝕜 := K) (-1) (φ (.inr (.inr a))) (φ (.inr (.inl b))))
      (matterJ' K Ψ (fun x => φ (.inl x)) fun a => φ (.inr a)) = 0 := by
  have e := total_prod h a b m regular_J
  rwa [(isMatter_matterReal h).represents.val_J (ev_pΨ _ _) rfl] at e

/-- **The total currents annihilate `T`.** -/
theorem total_T (a b : I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (φ (.inl (a, b)) + prod (𝕜 := K) (-1) (φ (.inr (.inr a))) (φ (.inr (.inl b))))
      (matterT' K p Ψ (fun x => φ (.inl x)) fun a => φ (.inr a)) = 0 := by
  have e := total_prod h a b m regular_T
  rwa [(isMatter_matterReal h).represents.val_T (ev_pΨ _ _) rfl (ev_pd _ _)] at e

/-- **The total currents annihilate `V`.** -/
theorem total_V (a b : I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (φ (.inl (a, b)) + prod (𝕜 := K) (-1) (φ (.inr (.inr a))) (φ (.inr (.inl b))))
      (matterV' K p Ψ (fun x => φ (.inl x)) fun a => φ (.inr a)) = 0 := by
  have e := total_prod h a b m regular_V
  rw [(isMatter_matterReal h).represents.val_V (ev_pΨ _ _) rfl (ev_pd _ _), map_smul] at e
  -- the formula has the value `2V`
  rw [← one_smul K (prod (𝕜 := K) _ _ _), ← ratHalf_mul_two, mul_smul, e, smul_zero]

end Commutant

end MatterFields

/-! ### The elements of the coset -/

section Coset

open MatterFields

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- The currents and the pairs in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
theorem matter_hasOPE (Ψ : K) : HasOPE (matterOPE p Ψ) (Sum.elim (matterCurr p Ψ) (matterPair p Ψ)) :=
  ((gen_hasOPE (glOPE p (Ψ - sdim K p) 1)).map VertexAlgebraTools.tensorInlHom).sum
    ((gen_hasOPE (pairOPE K p)).map VertexAlgebraTools.tensorInrHom)
    fun _ _ n => VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _

/-- **`J` lies in the coset.** -/
theorem cosetJ_mem {Ψ : K} : cosetJ p Ψ ∈ (cornerCoset p Ψ).carrier :=
  Submodule.smul_mem _ _ (mem_commutant.mpr fun x n => by
    rw [totalCurrent_eq]; exact total_J (matter_hasOPE p Ψ) x.1 x.2 n)

/-- **`T` lies in the coset.** -/
theorem cosetT_mem {Ψ : K} : cosetT p Ψ ∈ (cornerCoset p Ψ).carrier :=
  Submodule.smul_mem _ _ (mem_commutant.mpr fun x n => by
    rw [totalCurrent_eq]; exact total_T (matter_hasOPE p Ψ) x.1 x.2 n)

/-- **`V` lies in the coset.** -/
theorem cosetV_mem {Ψ : K} : cosetV p Ψ ∈ (cornerCoset p Ψ).carrier :=
  Submodule.smul_mem _ _ (mem_commutant.mpr fun x n => by
    rw [totalCurrent_eq]; exact total_V (matter_hasOPE p Ψ) x.1 x.2 n)

variable (Ψ : K)

/-- The weights of the generators: one for the currents, `1/2` for the pairs. -/
theorem gen_mem_matterWt (x : (I × I) ⊕ (I ⊕ I)) :
    Sum.elim (matterCurr p Ψ) (matterPair p Ψ) x ∈ matterWt p Ψ ((matterWeight p Ψ).wt x) := by
  refine ⟨Voa.gen _ x, (matterWeight p Ψ).mem_wtSpace.mpr ((matterWeight p Ψ).energy_gen x), ?_⟩
  rcases x with x | x
  · exact toTensor_inl _ _ x
  · exact toTensor_inr _ _ x

/-- The vacuum has the weight zero. -/
theorem vac_mem_matterWt : vac (𝕜 := K) ∈ matterWt p Ψ 0 :=
  ⟨vac (𝕜 := K), (matterWeight p Ψ).vac_mem_wtSpace, (toTensor _ _).map_vac⟩

private theorem isWeightFamily_matterWt : IsWeightFamily (matterWt p Ψ) where
  prod hx hy hc := prod_mem_matterWt hx hy (by rw [hc]; push_cast; ring)
  T hx hc := by
    rw [← prod_neg_two_vac]
    exact prod_mem_matterWt hx (vac_mem_matterWt p Ψ) (by rw [hc]; push_cast; ring)

/-- **`J` has the weight one.** -/
theorem cosetJ_wt : cosetJ p Ψ ∈ matterWt p Ψ 2 :=
  Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (sum_mem fun a _ =>
    (isWeightFamily_matterWt p Ψ).prod (gen_mem_matterWt p Ψ (.inr (.inr a))) (gen_mem_matterWt p Ψ (.inr (.inl a)))
      rfl)) (sum_mem fun a _ => gen_mem_matterWt p Ψ (.inl (a, a))))

/-- **`T` has the weight two.** -/
theorem cosetT_wt : cosetT p Ψ ∈ matterWt p Ψ 4 :=
  Submodule.smul_mem _ _ ((isWeightFamily_matterWt p Ψ).matterT' p Ψ (fun x => gen_mem_matterWt p Ψ (.inl x))
    fun a => by rcases a with a | a <;> exact gen_mem_matterWt p Ψ (.inr _))

/-- **`V` has the weight three.** -/
theorem cosetV_wt : cosetV p Ψ ∈ matterWt p Ψ 6 :=
  Submodule.smul_mem _ _ ((isWeightFamily_matterWt p Ψ).matterV' p Ψ (fun x => gen_mem_matterWt p Ψ (.inl x))
    fun a => by rcases a with a | a <;> exact gen_mem_matterWt p Ψ (.inr _))

end Coset

end W1Infinity.BRST
