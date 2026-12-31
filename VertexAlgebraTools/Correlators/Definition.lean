module

public import VertexAlgebraTools.Series.IteratedLaurent
public import VertexAlgebraTools.Algebra.PassingSigns
public import VertexAlgebraTools.Basic.EvenAlgebras

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Correlators of vertex algebras

Let `ε : V → R` be a linear functional on a vertex superalgebra, `v ∈ V`, and `b₀, …, b_{n-1} ∈ V`. The correlator

`cor ε b v = ε(b_{n-1}(x_{n-1}) ⋯ b₁(x₁) b₀(x₀) v)`

is computed from the modes `b(x) = ∑ₘ b₍ₘ₎ x^{-m-1}`. It is an iterated Laurent series in the region
`|x₀| < |x₁| < ⋯`: the coefficient of `∏ xᵢ^{eᵢ}` is `ε(b_{n-1}₍₋₁₋ₑ₎ ⋯ b₀₍₋₁₋ₑ₎ v)` (`coeff_cor`). The field at the
point `x₀` acts first.

Correlators are multilinear in the fields, a derivative of a field is a derivative of the correlator (`cor_T`), and
homomorphisms preserve them (`cor_hom`, and `map_cor` for a change of the base ring). These rules contain no signs, and
they hold for all fields. If the functional vanishes on the odd vectors, the correlators of even and odd fields whose
total parity is odd vanish (`cor_eq_zero_of_odd`). Correlators in a tensor product factorize, see
`VertexAlgebraTools.Correlators.TensorProducts`.

Let the functional `ε` vanish on the images of the creation modes `X₍₋₁₋ₘ₎`, `m ≥ 0`, of a field `X` (`KillsCreation`).
Then a creation mode of `X` that acts on the vector `v` can be moved to the other points. In an algebra without odd
vectors (`cor_creation_mode`)

`ε(b_{n-1}(x_{n-1}) ⋯ b₀(x₀) X₍₋₁₋ₘ₎v) = -∑ⱼ ∑_q (-1)^q C(m+q, q) xⱼ^(-m-1-q) ε(⋯ (X₍q₎bⱼ)(xⱼ) ⋯ v)`.

If `X` has the parity `r` and the fields `bₖ` have the parities `πₖ`, the same holds with the signs for passing a mode
of `X` from the left to the place where it acts: the correlator with `X₍q₎bⱼ` is multiplied by `∏_{k > j} (-1)^{r πₖ}`
(`passSign`, see `VertexAlgebraTools.Algebra.PassingSigns`), and the one with `X₍₋₁₋ₘ₎v` by
`(-1)^{r (π₀ + ⋯ + π_{n-1})}` (`cor_creation_mode_of_homogeneous`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open Ser

universe u v w

section Definition

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  (ε : V →ₗ[R] R)

/-- The correlator `ε(b_{n-1}(x_{n-1}) ⋯ b₀(x₀) v)`. -/
def cor : ∀ {n : ℕ}, (Fin n → V) → V →+ Ser R n
  | 0, _ => ε.toAddMonoidHom
  | n + 1, b =>
    { toFun := fun v => (out n).symm (HahnSeries.ofSuppBddBelow
        (fun e : ℤ => cor (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) v)) (by
          obtain ⟨M, hM⟩ := truncation (𝕜 := R) (b 0) v
          refine ⟨-(M : ℤ), fun e he => ?_⟩
          by_contra h
          exact he (by
            change cor (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) v) = 0
            rw [hM _ (by omega), map_zero])))
      map_zero' := ext_head fun e => by
        change cor (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) 0) = _
        rw [map_zero, map_zero, head_zero]
      map_add' := fun v w => ext_head fun e => by
        rw [head_add]
        change cor (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) (v + w)) = _
        rw [map_add, map_add]
        rfl }

/-- The correlator without fields. -/
theorem cor_zero (b : Fin 0 → V) (v : V) : cor ε b v = ε v := rfl

/-- The coefficient of `x₀ᵉ` in a correlator: the mode `b₀₍₋₁₋ₑ₎` acts on the vector `v`. -/
theorem head_cor {n : ℕ} (b : Fin (n + 1) → V) (v : V) (e : ℤ) :
    head (cor ε b v) e = cor ε (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) v) := rfl

/-- The product of modes `b_{n-1}₍ₘ₎ ⋯ b₀₍ₘ₎ v`. -/
def modes : ∀ {n : ℕ}, (Fin n → V) → (Fin n → ℤ) → V → V
  | 0, _, _, v => v
  | _ + 1, b, m, v => modes (Fin.tail b) (Fin.tail m) (prod (𝕜 := R) (m 0) (b 0) v)

/-- **The coefficients of a correlator are the matrix elements of products of modes.** -/
theorem coeff_cor : ∀ {n : ℕ} (b : Fin n → V) (v : V) (e : Fin n → ℤ),
    coeff (cor ε b v) e = ε (modes (R := R) b (fun i => -1 - e i) v)
  | 0, _, _, _ => rfl
  | _ + 1, b, v, e => coeff_cor (Fin.tail b) (prod (𝕜 := R) (-1 - e 0) (b 0) v) (Fin.tail e)

/-- A multiple of the vector `v` multiplies the correlator by a constant. -/
theorem cor_smul : ∀ {n : ℕ} (b : Fin n → V) (r : R) (v : V),
    cor ε b (r • v) = const R n r * cor ε b v
  | 0, _, r, v => map_smul ε r v
  | n + 1, b, r, v => ext_head fun e => by
    rw [const_succ, head_lift_mul, head_cor, head_cor, map_smul, cor_smul]

/-- A multiple of the functional multiplies the correlator by a constant. -/
theorem cor_smul_left (c : R) : ∀ {n : ℕ} (b : Fin n → V) (v : V), cor (c • ε) b v = const R n c * cor ε b v
  | 0, _, _ => rfl
  | n + 1, b, v => ext_head fun e => by rw [const_succ, head_lift_mul, head_cor, head_cor, cor_smul_left c]

/-! ### Multilinearity -/

/-- The correlator is additive in the field at every point. -/
theorem cor_update_add : ∀ {n : ℕ} (b : Fin n → V) (i : Fin n) (y z : V) (v : V),
    cor ε (Function.update b i (y + z)) v =
      cor ε (Function.update b i y) v + cor ε (Function.update b i z) v
  | 0, _, i, _, _, _ => i.elim0
  | n + 1, b, i, y, z, v => ext_head fun e => by
    rw [head_add, head_cor, head_cor, head_cor]
    induction i using Fin.cases with
    | zero =>
      rw [Fin.tail_update_zero, Fin.tail_update_zero, Fin.tail_update_zero, Function.update_self,
        Function.update_self, Function.update_self, map_add, LinearMap.add_apply, map_add]
    | succ j =>
      rw [Fin.tail_update_succ, Fin.tail_update_succ, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cor_update_add]

/-- A multiple of the field at one point multiplies the correlator by a constant. -/
theorem cor_update_smul : ∀ {n : ℕ} (b : Fin n → V) (i : Fin n) (r : R) (y : V) (v : V),
    cor ε (Function.update b i (r • y)) v = const R n r * cor ε (Function.update b i y) v
  | 0, _, i, _, _, _ => i.elim0
  | n + 1, b, i, r, y, v => ext_head fun e => by
    rw [const_succ, head_lift_mul, head_cor, head_cor]
    induction i using Fin.cases with
    | zero =>
      rw [Fin.tail_update_zero, Fin.tail_update_zero, Function.update_self, Function.update_self,
        map_smul, LinearMap.smul_apply, cor_smul]
    | succ j =>
      rw [Fin.tail_update_succ, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cor_update_smul]

/-- **A derivative of a field is a derivative of the correlator.** -/
theorem cor_T : ∀ {n : ℕ} (b : Fin n → V) (i : Fin n) (y : V) (v : V),
    cor ε (Function.update b i (T (𝕜 := R) y)) v = D i (cor ε (Function.update b i y) v)
  | 0, _, i, _, _ => i.elim0
  | n + 1, b, i, y, v => ext_head fun e => by
    induction i using Fin.cases with
    | zero =>
      rw [head_D_zero, head_cor, head_cor, Fin.tail_update_zero, Fin.tail_update_zero,
        Function.update_self, Function.update_self, prod_T_left, cor_smul]
      have e1 : -1 - e - 1 = -1 - (e + 1) := by ring
      have e2 : const R n (-((-1 - e : ℤ) : R)) = ((e + 1 : ℤ) : Ser R n) := by
        rw [← map_intCast (const R n)]; congr 1; push_cast; ring
      rw [e1, e2]
    | succ j =>
      rw [head_D_succ, head_cor, head_cor, Fin.tail_update_succ, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cor_T]

/-- An insertion of the vacuum at the innermost point has no effect. -/
theorem cor_vac_zero {n : ℕ} (b : Fin (n + 1) → V) (hb : b 0 = vac (𝕜 := R)) (v : V) :
    cor ε b v = lift n (cor ε (Fin.tail b) v) := ext_head fun e => by
  rw [head_cor, head_lift, hb]
  split
  · rename_i h; rw [h, sub_zero, vac_neg_one]
  · rename_i h; rw [vac_prod_ne _ _ (by omega), map_zero]

/-- The correlator of vacuum insertions. -/
theorem cor_vac : ∀ {n : ℕ} (v : V), cor ε (fun _ : Fin n => vac (𝕜 := R)) v = const R n (ε v)
  | 0, _ => rfl
  | n + 1, v => by
    rw [cor_vac_zero ε _ rfl, const_succ]
    exact congrArg _ (cor_vac v)

/-- The correlator vanishes, if one of the fields is zero. -/
theorem cor_eq_zero {n : ℕ} (b : Fin n → V) (i : Fin n) (hb : b i = 0) (v : V) : cor ε b v = 0 := by
  have h := cor_update_smul ε b i 0 0 v
  rw [smul_zero, map_zero, zero_mul, ← hb, Function.update_eq_self] at h
  exact h

/-! ### Correlators of odd total parity -/

variable {ε} (hε : ∀ v : V, ε (proj (𝕜 := R) .odd v) = 0)
include hε

/-- The correlator of fields `bₖ` of the parities `πₖ`, applied to a vector `v` of the parity `q`, vanishes, if the sum
of all parities is odd and the functional vanishes on the odd vectors. -/
theorem cor_apply_eq_zero_of_odd : ∀ {n : ℕ} {b : Fin n → V} {π : Fin n → Parity}
    (_ : ∀ k, proj (𝕜 := R) (π k) (b k) = b k) {v : V} {q : Parity} (_ : proj (𝕜 := R) q v = v)
    (_ : ∑ k, π k + q = .odd), cor ε b v = 0
  | 0, _, _, _, v, _, hv, h => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
    subst h
    exact (congrArg ε hv).symm.trans (hε v)
  | n + 1, b, π, hb, v, q, hv, h => ext_head fun e => by
    rw [head_cor, head_zero]
    refine cor_apply_eq_zero_of_odd (π := Fin.tail π) (fun k => hb k.succ) (isHomog_prod _ (hb 0) hv) ?_
    rw [← h, Fin.sum_univ_succ, ← add_assoc, add_comm (π 0)]
    rfl

/-- **Correlators of odd total parity vanish**, if the functional vanishes on the odd vectors. Here the field `bₖ` has
the parity `πₖ`. -/
theorem cor_eq_zero_of_odd {n : ℕ} {b : Fin n → V} {π : Fin n → Parity} (hb : ∀ k, proj (𝕜 := R) (π k) (b k) = b k)
    (hπ : ∑ k, π k = .odd) : cor ε b (vac (𝕜 := R)) = 0 :=
  cor_apply_eq_zero_of_odd hε hb proj_vac ((Parity.add_even _).trans hπ)

end Definition

/-! ### Homomorphisms -/

section Hom

universe u' v'

variable {R : Type u} [CommRing R] [Algebra ℚ R] {S : Type u'} [CommRing S] [Algebra ℚ S] {f : R →+* S}
  {V : Type v} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  {W : Type v'} [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]

/-- **Homomorphisms preserve correlators**, also if they change the base ring. -/
theorem map_cor {φ : V →ₛₗ[f] W} (hφ : IsVertexHom φ) {ε : V →ₗ[R] R} {ε' : W →ₗ[S] S}
    (hε : ∀ v, ε' (φ v) = f (ε v)) : ∀ {n : ℕ} (b : Fin n → V) (v : V),
    Ser.map f n (cor ε b v) = cor ε' (fun i => φ (b i)) (φ v)
  | 0, _, v => (hε v).symm
  | n + 1, b, v => ext_head fun e => by
    rw [head_map, head_cor, head_cor, map_cor hφ hε, hφ.map_prod]
    rfl

omit [Algebra ℚ R] in
/-- The identity of the base ring induces the identity on series. -/
theorem ser_map_id : ∀ {n : ℕ} (g : Ser R n), Ser.map (RingHom.id R) n g = g
  | 0, _ => rfl
  | n + 1, g => ext_head fun e => by rw [head_map, ser_map_id]

/-- Homomorphisms preserve correlators. -/
theorem cor_hom {U : Type v'} [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U]
    (φ : VertexAlgHom R V U) {ε : V →ₗ[R] R} {ε' : U →ₗ[R] R} (hε : ∀ v, ε' (φ v) = ε v) {n : ℕ}
    (b : Fin n → V) (v : V) : cor ε' (fun i => φ (b i)) (φ v) = cor ε b v := by
  have h := map_cor (isVertexHom_of_hom φ) (ε := ε) (ε' := ε') hε b v
  rw [ser_map_id] at h
  exact h.symm

end Hom

/-! ### Creation modes -/

section CreationModes

open Finset (range)

variable {R : Type u} [CommRing R] {n : ℕ} [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V] {ω : V →ₗ[R] R}

/-- `P n a b` is the product `a₍ₙ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

/-- The functional `ω` vanishes on the images of the creation modes `X₍₋₁₋ᵣ₎`, `r ≥ 0`. -/
def KillsCreation (ω : V →ₗ[R] R) (X : V) : Prop := ∀ (r : ℕ) (v : V), ω (P (-1 - (r : ℤ)) X v) = 0

/-- The correlator is additive in the vector at the origin. -/
theorem cor_sum (b : Fin n → V) {ι : Type*} (s : Finset ι) (f : ι → V) :
    cor ω b (∑ i ∈ s, f i) = ∑ i ∈ s, cor ω b (f i) := map_sum _ _ _

/-- An integer multiple of the vector at the origin multiplies the correlator by the integer. -/
theorem cor_int_smul (b : Fin n → V) (z : ℤ) (v : V) : cor ω b ((z : R) • v) = (z : Ser R n) * cor ω b v := by
  rw [cor_smul, map_intCast]

/-- The binomial coefficient `C(-1-r, q) = (-1)^q C(r+q, q)`. -/
theorem genChoose_neg_one_sub (r q : ℕ) :
    genChoose (((-1 - (r : ℤ) : ℤ)) : R) q = (((-1) ^ q * ((r + q).choose q : ℤ) : ℤ) : R) := by
  have h := genChoose_neg (𝕜 := R) (((-1 - (r : ℤ) : ℤ)) : R) q
  have h1 : (q : R) - ((-1 - (r : ℤ) : ℤ) : R) - 1 = ((r + q : ℕ) : R) := by push_cast; ring
  rw [h1, genChoose_natCast] at h
  push_cast at h ⊢
  have h2 : ((-1 : R) ^ q) * ((-1 : R) ^ q) = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : R) ^ q * h - genChoose (-1 - (r : R)) q * h2

/-- **A creation mode of `X` that acts on the vector at the origin** moves to the other points. Here `X` has the parity
`r`, and the fields `bⱼ` have the parities `πⱼ`. The sign on the left-hand side is the one for passing all fields. -/
theorem cor_creation_mode_of_homogeneous {X : V} (hX : KillsCreation ω X) {r : Parity} (hr : proj (𝕜 := R) r X = X)
    {Q : ℕ} : ∀ {n : ℕ} (b : Fin n → V) (π : Fin n → Parity) (_ : ∀ j, proj (𝕜 := R) (π j) (b j) = b j)
    (_ : ∀ j, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (m : ℕ) (v : V),
    const R n (Parity.koszulSign R r (∑ j, π j)) * cor ω b (P (-1 - (m : ℤ)) X v) =
      -∑ j, ∑ q ∈ range Q, (((-1) ^ q * ((m + q).choose q : ℤ) : ℤ) : Ser R n) *
        (xinv j ^ (m + 1 + q) * (const R n (passSign R r π j) * cor ω (Function.update b j (P q X (b j))) v))
  | 0, b, _, _, _, m, v => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, neg_zero]
    exact (congrArg _ (hX m v)).trans (mul_zero _)
  | n + 1, b, π, hπ, hQ, m, v => ext_head fun e => by
    -- the creation mode moves past the field at `x₀`
    have hcomm : Parity.koszulSign R r (π 0) • P (-1 - e) (b 0) (P (-1 - (m : ℤ)) X v) =
        P (-1 - (m : ℤ)) X (P (-1 - e) (b 0) v) - ∑ q ∈ range Q, (((-1) ^ q * ((m + q).choose q : ℤ) : ℤ) : R) •
          P (-1 - (e + (m + 1 + q : ℕ))) (P q X (b 0)) v := by
      have h := borcherds_comm (𝕜 := R) v (-1 - (m : ℤ)) (-1 - e) hr (hπ 0)
      rw [finiteSum_eq_sum_range (N := Q) fun q hq => by
        rw [hQ 0 q hq, map_zero, LinearMap.zero_apply, smul_zero]] at h
      refine (sub_sub_cancel _ _).symm.trans (congrArg _ (h.trans (Finset.sum_congr rfl fun q _ => ?_)))
      rw [genChoose_neg_one_sub,
        show -1 - (m : ℤ) + (-1 - e) - (q : ℤ) = -1 - (e + (m + 1 + q : ℕ)) by push_cast; ring]
    rw [const_succ, head_lift_mul, head_cor, koszulSign_sum_succ, mul_comm (Parity.koszulSign R r (π 0)), map_mul,
      mul_assoc, ← cor_smul, hcomm, map_sub, mul_sub, passSign_zero_eq_sum,
      cor_creation_mode_of_homogeneous hX hr (Fin.tail b) (Fin.tail π) (fun j => hπ j.succ) (fun j => hQ j.succ),
      ← passSign_zero_eq_sum, cor_sum, head_neg, ← headHom_apply, map_sum, Fin.sum_univ_succ, map_sum, neg_add,
      sub_eq_add_neg, add_comm]
    congr 1
    · rw [Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
      rw [headHom_apply, cor_int_smul, head_int_mul, head_xinv_zero_pow_mul, const_succ, head_lift_mul, head_cor,
        Function.update_self, Fin.tail_update_zero, mul_left_comm]
    · refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [headHom_apply, head_int_mul, head_succ_pow_mul, const_succ, head_lift_mul, passSign_succ, head_cor,
        Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm]
      rfl

/-- A creation mode of `X` that acts on the vector at the origin, in an algebra without odd vectors. -/
theorem cor_creation_mode [AllEven R V] {X : V} (hX : KillsCreation ω X) {Q : ℕ} {n : ℕ} (b : Fin n → V)
    (hQ : ∀ j, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (r : ℕ) (v : V) :
    cor ω b (P (-1 - (r : ℤ)) X v) = -∑ j, ∑ q ∈ range Q, (((-1) ^ q * ((r + q).choose q : ℤ) : ℤ) : Ser R n) *
      (xinv j ^ (r + 1 + q) * cor ω (Function.update b j (P q X (b j))) v) := by
  simpa only [Parity.koszulSign_even_left, passSign_even_left, map_one, one_mul] using
    cor_creation_mode_of_homogeneous hX (AllEven.proj_even_eq X) b (fun _ => .even) (fun j => AllEven.proj_even_eq _)
      hQ r v

/-- The derivatives of a field `J` have the property `KillsCreation` if `J` has it. -/
theorem KillsCreation.iter_T {J : V} (hJ : KillsCreation ω J) (p : ℕ) :
    KillsCreation ω ((T (𝕜 := R))^[p] J) := fun r v => by
  rw [prod_iter_T_left, map_smul, show -1 - (r : ℤ) - p = -1 - ((r + p : ℕ) : ℤ) by push_cast; ring, hJ, smul_zero]

end CreationModes

end VertexAlgebraTools
