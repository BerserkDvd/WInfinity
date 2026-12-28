module

public import W1Infinity.BRST.LineOperators.LeadingTerms.LineFree

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Multiplication by the letters, derivatives, and restriction of the index set

Let `τ` be a representation of `𝔤𝔩(M|L)` on the space with the basis `J`, and let `F` be the free supercommutative
algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` (`LineFree K n p`). This file contains three kinds of linear maps
on `τ ⊗ F`.

* `letterOp τ g m`: **the multiplication by the letter** `g₍ₘ₎`, `u ⊗ f ↦ (-1)^{|g||u|} u ⊗ g₍ₘ₎f`. The commutator
  with the action of a matrix unit is given by the action on the letter (`lineOp_letterOp`).
* `letterDeriv τ g k`: **the derivative** with respect to the letter `g₍ₖ₎`. It satisfies the Leibniz rule
  (`letterDeriv_letterOp`), and it annihilates the vectors `u ⊗ 1` without letters (`letterDeriv_tmul_vac`). The
  derivatives of the polynomials exist by `exists_letterDeriv`.
* `lineRestr he hf hp`: **the restriction of the index set.** Let `e : I₀ → I` and `f : J₀ → J` be injective maps.
  This map from `(J →₀ K) ⊗ F` to `(J₀ →₀ K) ⊗ F₀`, where `F₀` is the algebra of the letters for the index set `I₀`,
  sets the letters `x_a`, `y_a` with `a ∉ e(I₀)` and the basis vectors `j ∉ f(J₀)` equal to zero, and it is the
  identity on the other letters and basis vectors (`lineRestr_letterOp`, `lineRestr_letterOp_eq_zero`,
  `lineRestr_tmul_vac`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Multiplication by a letter -/

section Operators

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J : Type*}
  (τ : GlRep K p J)

/-- **The multiplication by the letter** `g₍ₘ₎` on `τ ⊗ F`: `u ⊗ f ↦ (-1)^{|g||u|} u ⊗ g₍ₘ₎f`. -/
def letterOp (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  TensorProduct.map (τ.signOp (linePar n p g)) (Voa.op _ g m)

/-- The value of the multiplication by a letter on a pure tensor. -/
theorem letterOp_tmul (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (u : J →₀ K) (f : LineFree K n p) :
    letterOp τ g m (u ⊗ₜ f) = τ.signOp (linePar n p g) u ⊗ₜ Voa.op _ g m f := rfl

/-- **The action of a matrix unit and the multiplication by a letter**: the supercommutator is the multiplication by the
image of the letter under the matrix unit. -/
theorem lineOp_letterOp (x : I × I) (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineOp n τ x (letterOp τ g m z) =
      Parity.koszulSign K (p x.1 + p x.2) (linePar n p g) • letterOp τ g m (lineOp n τ x z) +
        Finsupp.linearCombination K (fun c => letterOp τ c m z) (lineAct K n p x g) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' =>
    simp only [map_add, h, h', smul_add, Finsupp.linearCombination_apply, Finsupp.sum_add]
    abel
  | tmul u f =>
    have h1 : Finsupp.linearCombination K (fun c => letterOp τ c m (u ⊗ₜ[K] f)) (lineAct K n p x g) =
        τ.signOp (p x.1 + p x.2 + linePar n p g) u ⊗ₜ[K]
          Finsupp.linearCombination K (fun c => Voa.op (commOPE K (linePar n p)) c m f) (lineAct K n p x g) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
        TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [letterOp_tmul, lineAct_par K n p x g c hc, Parity.add_comm (linePar n p g), TensorProduct.tmul_smul]
    rw [h1, letterOp_tmul, lineOp_tmul, lineOp_tmul, map_add, letterOp_tmul, letterOp_tmul, τ.op_signOp, lineDer_op,
      τ.signOp_signOp, τ.signOp_signOp, Parity.add_comm (linePar n p g) (p x.1 + p x.2),
      Parity.koszulSign_comm K (linePar n p g), TensorProduct.tmul_add, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_add, add_assoc]

end Operators

/-! ### Derivatives -/

section Derivatives

/-- **Derivatives with respect to a letter.** On the polynomials in supercommuting letters there is an operator `D`
that annihilates the polynomial `1` and satisfies the Leibniz rule `D(a₍ₘ₎v) = δ v + (-1)^{|g||a|} a₍ₘ₎D(v)`, where
`δ` is one if `a₍ₘ₎` is the letter `g₍ₖ₎`, and zero otherwise. -/
theorem exists_letterDeriv {R G : Type*} [CommRing R] {par : G → Parity} [DecidableEq G] (g : G) (k : ℤ) :
    ∃ D : Module.End R (commOPE R par).Voa, D (Voa.vac _) = 0 ∧ ∀ a m v, m < 0 → D (Voa.op _ a m v) =
      (if a = g ∧ m = k then v else 0) + Parity.koszulSign R (par g) (par a) • Voa.op _ a m (D v) := by
  let V := (commOPE R par).Voa
  -- the action of the letter `a₍ₘ₎` on the pairs of a polynomial and of its derivative
  let t : G → ℤ → Module.End R (V × V) := fun a m =>
    (Voa.op _ a m ∘ₗ LinearMap.fst R V V).prod ((if a = g ∧ m = k then LinearMap.fst R V V else 0) +
      Parity.koszulSign R (par g) (par a) • Voa.op _ a m ∘ₗ LinearMap.snd R V V)
  have ht' : ∀ a m (z : V × V), t a m z = (Voa.op _ a m z.1,
      (if a = g ∧ m = k then z.1 else 0) + Parity.koszulSign R (par g) (par a) • Voa.op _ a m z.2) := fun a m z => by
    refine Prod.ext rfl ?_
    change ((if a = g ∧ m = k then LinearMap.fst R V V else 0) + _ : V × V →ₗ[R] V) z = _
    rw [LinearMap.add_apply]
    congr 1
    split_ifs <;> rfl
  have ht : ∀ a b l m, l < 0 → m < 0 → ∀ z,
      t a l (t b m z) = Parity.koszulSign R (par a) (par b) • t b m (t a l z) := by
    intro a b l m _ _ z
    have e1 : ∀ v : V, (if a = g ∧ l = k then Voa.op (commOPE R par) b m v else 0) =
        (Parity.koszulSign R (par a) (par b) * Parity.koszulSign R (par g) (par b)) •
          Voa.op _ b m (if a = g ∧ l = k then v else 0) := fun v => by
      split_ifs with h
      · rw [h.1, Parity.koszulSign_mul_self, one_smul]
      · rw [map_zero, smul_zero]
    have e2 : ∀ v : V, Parity.koszulSign R (par g) (par a) •
        Voa.op (commOPE R par) a l (if b = g ∧ m = k then v else 0) =
          Parity.koszulSign R (par a) (par b) • if b = g ∧ m = k then Voa.op _ a l v else 0 := fun v => by
      split_ifs with h
      · rw [h.1, Parity.koszulSign_comm R (par g)]
      · rw [map_zero, smul_zero, smul_zero]
    rw [ht', ht', ht', ht', Prod.smul_mk]
    refine Prod.ext (comm_op_op a b l m z.1) ?_
    simp only [map_add, map_smul, smul_add]
    rw [e1, e2, comm_op_op a b l m z.2]
    module
  obtain ⟨Λ, h1, h2⟩ := exists_freeLift (par := par) t ht (Voa.vac _, 0)
  -- the first component is the identity
  have h3 : ∀ v, (Λ v).1 = v := fun v => by
    refine Voa.linearMap_ext (f := LinearMap.fst R V V ∘ₗ Λ) (g := LinearMap.id) (congrArg Prod.fst h1)
      (fun a m v hm hv => ?_) v
    have hv' : (Λ v).1 = v := hv
    change (Λ (Voa.op _ a m v)).1 = Voa.op _ a m v
    rw [h2 a m v hm, ht', hv']
  refine ⟨LinearMap.snd R V V ∘ₗ Λ, congrArg Prod.snd h1, fun a m v hm => ?_⟩
  change (Λ (Voa.op _ a m v)).2 = _ + _ • Voa.op _ a m (Λ v).2
  rw [h2 a m v hm, ht', h3]

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J : Type*}
  (τ : GlRep K p J)

/-- **The derivative with respect to the letter** `g₍ₖ₎` on `τ ⊗ F`, with the sign `(-1)^{|g||u|}` on `u ⊗ f`. -/
def letterDeriv (g : Fin n ⊕ (I ⊕ I)) (k : ℤ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  TensorProduct.map (τ.signOp (linePar n p g)) (exists_letterDeriv (R := K) (par := linePar n p) g k).choose

/-- The derivatives annihilate the vectors without letters. -/
theorem letterDeriv_tmul_vac (g : Fin n ⊕ (I ⊕ I)) (k : ℤ) (u : J →₀ K) :
    letterDeriv τ g k (u ⊗ₜ[K] Voa.vac (commOPE K (linePar n p))) = 0 := by
  rw [letterDeriv, TensorProduct.map_tmul, (exists_letterDeriv (R := K) (par := linePar n p) g k).choose_spec.1,
    TensorProduct.tmul_zero]

/-- **The Leibniz rule** for the derivative with respect to a letter. -/
theorem letterDeriv_letterOp (g g' : Fin n ⊕ (I ⊕ I)) (k : ℤ) {m : ℤ} (hm : m < 0)
    (z : (J →₀ K) ⊗[K] LineFree K n p) : letterDeriv τ g k (letterOp τ g' m z) = (if g' = g ∧ m = k then z else 0) +
      Parity.koszulSign K (linePar n p g) (linePar n p g') • letterOp τ g' m (letterDeriv τ g k z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' =>
    simp only [map_add, h, h', smul_add]
    split_ifs <;> abel
  | tmul u f =>
    have h := (exists_letterDeriv (R := K) (par := linePar n p) g k).choose_spec.2 g' m f hm
    rw [letterOp_tmul, letterDeriv, TensorProduct.map_tmul, TensorProduct.map_tmul, letterOp_tmul, h,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, τ.signOp_signOp, τ.signOp_signOp,
      Parity.add_comm (linePar n p g')]
    congr 1
    split_ifs with h1
    · rw [h1.1, Parity.add_self, τ.signOp_even]
    · rw [TensorProduct.tmul_zero]

end Derivatives

/-! ### Restriction of the index set -/

section Restriction

/-- **The restriction to a part of the basis**: for an injective map `f : J₀ → J` the linear map with `f(j) ↦ j` that
sets the basis vectors that do not belong to `f(J₀)` equal to zero. -/
def basisRestr {K J J₀ : Type*} [Field K] {f : J₀ → J} (hf : Function.Injective f) : (J →₀ K) →ₗ[K] (J₀ →₀ K) :=
  Finsupp.lcomapDomain f hf

/-- The coordinates of the restriction. -/
theorem basisRestr_apply {K J J₀ : Type*} [Field K] {f : J₀ → J} (hf : Function.Injective f) (u : J →₀ K) (j : J₀) :
    basisRestr hf u j = u (f j) := rfl

variable {K : Type*} [Field K] {I I₀ : Type*} {n : ℕ} {p : I → Parity} {p₀ : I₀ → Parity} {J J₀ : Type*} {e : I₀ → I}
  {f : J₀ → J}

/-- The letters `t_k`, `x_a`, `y_a` for the index set `I₀` as letters for the index set `I`. -/
def letterIncl (n : ℕ) (e : I₀ → I) : Fin n ⊕ (I₀ ⊕ I₀) → Fin n ⊕ (I ⊕ I) := Sum.map id (Sum.map e e)

/-- The map of the letters is injective. -/
theorem letterIncl_injective (he : Function.Injective e) : Function.Injective (letterIncl n e) :=
  Function.injective_id.sumMap (he.sumMap he)

/-- The map of the letters preserves the parity. -/
theorem linePar_letterIncl (hp : ∀ a, p (e a) = p₀ a) (g : Fin n ⊕ (I₀ ⊕ I₀)) :
    linePar n p (letterIncl n e g) = linePar n p₀ g := by
  rcases g with k | a | a
  · rfl
  · exact hp a
  · exact hp a

variable (K n) in
/-- The restriction of the letters: `letterIncl n e c ↦ c` for the letters `c` for the index set `I₀`, and the other
letters are mapped to zero. -/
def letterRestr (he : Function.Injective e) (g : Fin n ⊕ (I ⊕ I)) : (Fin n ⊕ (I₀ ⊕ I₀)) →₀ K :=
  basisRestr (letterIncl_injective he) (Finsupp.single g 1)

/-- The restriction maps the letter `letterIncl n e c` to `c`. -/
private theorem letterRestr_letterIncl (he : Function.Injective e) (c : Fin n ⊕ (I₀ ⊕ I₀)) :
    letterRestr K n he (letterIncl n e c) = Finsupp.single c 1 := by
  classical
  ext c'
  rw [letterRestr, basisRestr_apply, Finsupp.single_apply, Finsupp.single_apply]
  exact ite_congr (propext (letterIncl_injective he).eq_iff) (fun _ => rfl) fun _ => rfl

/-- The restriction maps the letters that do not come from the index set `I₀` to zero. -/
private theorem letterRestr_eq_zero (he : Function.Injective e) {g : Fin n ⊕ (I ⊕ I)}
    (hg : g ∉ Set.range (letterIncl n e)) : letterRestr K n he g = 0 := by
  ext c
  rw [letterRestr, basisRestr_apply]
  exact Finsupp.single_eq_of_ne fun h => hg ⟨c, h⟩

/-- The restriction preserves the parity of the letters. -/
theorem letterRestr_par (he : Function.Injective e) (hp : ∀ a, p (e a) = p₀ a) (g : Fin n ⊕ (I ⊕ I)) :
    ∀ c ∈ (letterRestr K n he g).support, linePar n p₀ c = linePar n p g := fun c hc => by
  have h : letterIncl n e c = g := by
    by_contra h
    refine Finsupp.mem_support_iff.mp hc ?_
    rw [letterRestr, basisRestr_apply]
    exact Finsupp.single_eq_of_ne h
  rw [← h, linePar_letterIncl hp]

variable [Algebra ℚ K]

/-- The restriction of the polynomials in the letters: the homomorphism that sets the letters `x_a`, `y_a` with
`a ∉ e(I₀)` equal to zero. -/
def freeRestr (he : Function.Injective e) (hp : ∀ a, p (e a) = p₀ a) : LineFree K n p →ₗ[K] LineFree K n p₀ :=
  (letterHom (letterRestr K n he) (letterRestr_par he hp)).toLinearMap

/-- The restriction maps the polynomial `1` to `1`. -/
theorem freeRestr_vac (he : Function.Injective e) (hp : ∀ a, p (e a) = p₀ a) :
    freeRestr (K := K) (n := n) he hp (Voa.vac _) = Voa.vac _ := VertexAlgHom.map_vac _

/-- The restriction commutes with the multiplication by a letter for the index set `I₀`. -/
theorem freeRestr_op (he : Function.Injective e) (hp : ∀ a, p (e a) = p₀ a) (c : Fin n ⊕ (I₀ ⊕ I₀)) (m : ℤ)
    (v : LineFree K n p) : freeRestr he hp (Voa.op _ (letterIncl n e c) m v) = Voa.op _ c m (freeRestr he hp v) := by
  refine (letterHom_op (letterRestr_par he hp) _ m v).trans ?_
  rw [letterRestr_letterIncl, Finsupp.linearCombination_single, one_smul, Voa.prod_gen]
  rfl

/-- The restriction annihilates the multiples of the other letters. -/
theorem freeRestr_op_eq_zero (he : Function.Injective e) (hp : ∀ a, p (e a) = p₀ a) {g : Fin n ⊕ (I ⊕ I)}
    (hg : g ∉ Set.range (letterIncl n e)) (m : ℤ) (v : LineFree K n p) : freeRestr he hp (Voa.op _ g m v) = 0 := by
  refine (letterHom_op (letterRestr_par he hp) _ m v).trans ?_
  rw [letterRestr_eq_zero he hg, map_zero, map_zero, LinearMap.zero_apply]

/-- **The restriction of the index sets** `I₀ → I` and `J₀ → J`: the linear map from `(J →₀ K) ⊗ F` to
`(J₀ →₀ K) ⊗ F₀` that sets the letters `x_a`, `y_a` with `a ∉ e(I₀)` and the basis vectors `j ∉ f(J₀)` equal to zero.
-/
def lineRestr (he : Function.Injective e) (hf : Function.Injective f) (hp : ∀ a, p (e a) = p₀ a) :
    (J →₀ K) ⊗[K] LineFree K n p →ₗ[K] (J₀ →₀ K) ⊗[K] LineFree K n p₀ :=
  TensorProduct.map (basisRestr hf) (freeRestr he hp)

variable (he : Function.Injective e) (hf : Function.Injective f) (hp : ∀ a, p (e a) = p₀ a)

/-- The value of the restriction on a pure tensor. -/
theorem lineRestr_tmul (u : J →₀ K) (v : LineFree K n p) :
    lineRestr he hf hp (u ⊗ₜ[K] v) = basisRestr hf u ⊗ₜ[K] freeRestr he hp v := rfl

/-- The value of the restriction on a vector `u ⊗ 1` without letters. -/
theorem lineRestr_tmul_vac (u : J →₀ K) : lineRestr (n := n) he hf hp (u ⊗ₜ[K] Voa.vac _) =
    basisRestr hf u ⊗ₜ[K] Voa.vac _ := by rw [lineRestr_tmul, freeRestr_vac]

variable [DecidableEq I] [DecidableEq I₀]

/-- **The restriction commutes with the multiplication by a letter** for the index set `I₀`. Here `τ` and `τ₀` are
representations on the spaces with the bases `J` and `J₀` such that `f` preserves the parity. -/
theorem lineRestr_letterOp {τ : GlRep K p J} {τ₀ : GlRep K p₀ J₀} (hτ : ∀ j, τ.par (f j) = τ₀.par j)
    (c : Fin n ⊕ (I₀ ⊕ I₀)) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineRestr he hf hp (letterOp τ (letterIncl n e c) m z) = letterOp τ₀ c m (lineRestr he hf hp z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, h, h']
  | tmul u v =>
    have h : basisRestr hf (τ.signOp (linePar n p (letterIncl n e c)) u) =
        τ₀.signOp (linePar n p₀ c) (basisRestr hf u) := by
      ext j
      rw [GlRep.signOp_apply, basisRestr_apply, basisRestr_apply, GlRep.signOp_apply, hτ, linePar_letterIncl hp]
    rw [letterOp_tmul, lineRestr_tmul, lineRestr_tmul, letterOp_tmul, freeRestr_op, h]

omit [DecidableEq I₀] in
/-- The restriction annihilates the multiples of the other letters. -/
theorem lineRestr_letterOp_eq_zero (τ : GlRep K p J) {g : Fin n ⊕ (I ⊕ I)} (hg : g ∉ Set.range (letterIncl n e))
    (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) : lineRestr he hf hp (letterOp τ g m z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, h, h', add_zero]
  | tmul u v => rw [letterOp_tmul, lineRestr_tmul, freeRestr_op_eq_zero he hp hg, TensorProduct.tmul_zero]

end Restriction

end W1Infinity.BRST
