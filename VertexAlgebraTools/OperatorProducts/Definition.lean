module

public import Mathlib.Algebra.FreeAlgebra
public import VertexAlgebraTools.Algebra.DualNumbers
public import VertexAlgebraTools.Algebra.SignsAndSums
public import Mathlib.Algebra.RingQuot

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lists of linear operator products, and their mode algebras

`LinearOPE R G` is a list of singular operator products between generators `a, b, c, … : G` of given parities,

`a(z)b(w) ~ (∑ c, lin a b c • c(w) + simple a b)/(z-w) + double a b/(z-w)²`.

No skew-symmetry and no Jacobi identity is required. The mode algebra `ModeAlg D` is the associative algebra with
generators `a₍ₘ₎`, `m : ℤ`, and the relations

`a₍ₘ₎b₍ₙ₎ - (-1)^{|a||b|} b₍ₙ₎a₍ₘ₎ = ∑ c, lin a b c • c₍ₘ₊ₙ₎ + δ_{m+n,-1} simple a b + m δ_{m+n,0} double a b`.

* `ModeAlg.lift`: the universal property. Elements of an algebra that satisfy the relations (`ModeAlg.Satisfies`) define
  a homomorphism from the mode algebra.
* `ModeAlg.der`: values on the generators that are compatible with the relations (`ModeAlg.IsDer`) define a derivation.
  For the proof one writes a derivation as a homomorphism to the dual numbers.
* `ModeAlg.deriv` is the translation derivation `a₍ₘ₎ ↦ -m a₍ₘ₋₁₎`. A function `δ a m` for which the relations are
  homogeneous (`ModeAlg.IsDegree`) defines the derivation `a₍ₘ₎ ↦ δ a m a₍ₘ₎`.
* `ModeAlg.parityHom` is the parity automorphism `a₍ₘ₎ ↦ (-1)^{|a|} a₍ₘ₎`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


/-- Linear operator products with vacuum terms. -/
structure LinearOPE (R : Type*) [CommRing R] (G : Type*) where
  /-- The parity of a generator. -/
  par : G → Parity
  /-- The linear part of `a₍₀₎b`. -/
  lin : G → G → G →₀ R
  /-- The vacuum part of `a₍₀₎b`. -/
  simple : G → G → R
  /-- `a₍₁₎b`, a multiple of the vacuum. -/
  double : G → G → R
  /-- The linear part of `a₍₀₎b` has the parity `|a| + |b|`. -/
  lin_par : ∀ a b c, c ∈ (lin a b).support → par c = par a + par b
  /-- If `a` and `b` have different parities, then `a₍₀₎b` has no vacuum part. -/
  simple_par : ∀ a b, par a + par b = Parity.odd → simple a b = 0
  /-- If `a` and `b` have different parities, then `a₍₁₎b = 0`. -/
  double_par : ∀ a b, par a + par b = Parity.odd → double a b = 0

namespace LinearOPE

/-- A linear map can be applied to a linear combination term by term. -/
theorem map_linComb {R G M N F : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [FunLike F M N] [LinearMapClass F R M N] (f : F) (v : G → M) (l : G →₀ R) :
    f (Finsupp.linearCombination R v l) = Finsupp.linearCombination R (fun c => f (v c)) l := by
  simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul]

/-- A linear combination of zero vectors is zero. -/
theorem linComb_eq_zero {R G M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : G → M}
    (h : ∀ c, v c = 0) (l : G →₀ R) : Finsupp.linearCombination R v l = 0 := by
  rw [Finsupp.linearCombination_apply]
  exact Finset.sum_eq_zero fun c _ => (congrArg _ (h c)).trans (smul_zero _)

/-- Linear combinations are additive in the family of vectors. -/
theorem linComb_add {R G M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (v w : G → M) (l : G →₀ R) :
    Finsupp.linearCombination R (fun c => v c + w c) l =
      Finsupp.linearCombination R v l + Finsupp.linearCombination R w l := by
  simp only [Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add]

/-- A linear combination of the multiples `r • v c` is the multiple of the linear combination. -/
theorem linComb_smul {R G M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (r : R) (v : G → M) (l : G →₀ R) :
    Finsupp.linearCombination R (fun c => r • v c) l = r • Finsupp.linearCombination R v l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun c _ => smul_comm _ _ _

/-- A linear combination over a finite set as a sum over all elements. -/
theorem linComb_univ {R G M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype G] (v : G → M)
    (l : G →₀ R) : Finsupp.linearCombination R v l = ∑ x, l x • v x := by
  rw [Finsupp.linearCombination_apply]
  exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _

/-- A linear map on a space with a basis is the linear extension of its values on the basis vectors. -/
theorem linComb_apply_single {R G M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (f : (G →₀ R) →ₗ[R] M)
    (l : G →₀ R) : Finsupp.linearCombination R (fun c => f (Finsupp.single c 1)) l = f l :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun c => LinearMap.ext_ring (by simp)) l

variable {R G : Type*} [CommRing R] (D : LinearOPE R G)

/-- The scalar in the commutator of `a₍ₘ₎` and `b₍ₙ₎`. -/
def const (a b : G) (m n : ℤ) : R :=
  (if m + n = -1 then D.simple a b else 0) + if m + n = 0 then (m : R) * D.double a b else 0

/-- The constant term of `[a₍ₘ₎, b₍ₙ₎]` vanishes for `m + n ≥ 1`. -/
theorem const_eq_zero (a b : G) {m n : ℤ} (h : 1 ≤ m + n) : D.const a b m n = 0 := by
  rw [const, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- The annihilation operators commute up to linear terms: the constant term of `[a₍ₘ₎, b₍ₙ₎]` vanishes for
`m, n ≥ 0`. -/
theorem const_eq_zero_of_nonneg (a b : G) {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) : D.const a b m n = 0 := by
  rw [const, ite_eq_right (by omega), zero_add]
  split_ifs with h0
  · obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, zero_mul]
  · rfl

/-- The creation operators commute up to linear terms: the constant term of `[a₍ₘ₎, b₍ₙ₎]` vanishes for `m, n < 0`. -/
theorem const_eq_zero_of_neg (a b : G) {m n : ℤ} (hm : m < 0) (hn : n < 0) : D.const a b m n = 0 := by
  rw [const, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- The constant terms are compatible with the derivation `a₍ₘ₎ ↦ -m a₍ₘ₋₁₎`. -/
private theorem const_deriv (a b : G) (m n : ℤ) :
    (m : R) * D.const a b (m - 1) n + (n : R) * D.const a b m (n - 1) = 0 := by
  have e1 : m - 1 + n = m + n - 1 := by omega
  have e2 : m + (n - 1) = m + n - 1 := by omega
  rw [const, const, e1, e2]
  by_cases h0 : m + n = 0
  · have hn : (n : R) = -(m : R) := by
      have : n = -m := by omega
      rw [this, Int.cast_neg]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hn]
    ring
  · by_cases h1 : m + n = 1
    · have hn : (n : R) = 1 - (m : R) := by
        have : n = 1 - m := by omega
        rw [this, Int.cast_sub, Int.cast_one]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), hn, Int.cast_sub,
        Int.cast_one]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring

/-- The constant term of `[a₍ₘ₎, b₍ₙ₎]` vanishes if `a` and `b` have different parities. -/
theorem const_par (a b : G) (m n : ℤ) (h : D.par a + D.par b = Parity.odd) :
    D.const a b m n = 0 := by
  rw [const, D.simple_par a b h, D.double_par a b h, mul_zero, ite_self, ite_self, add_zero]

/-- The relations of the mode algebra. -/
inductive Rel : FreeAlgebra R (G × ℤ) → FreeAlgebra R (G × ℤ) → Prop
  /-- The commutation relation of `a₍ₘ₎` and `b₍ₙ₎`. -/
  | comm (a b : G) (m n : ℤ) : Rel (FreeAlgebra.ι R (a, m) * FreeAlgebra.ι R (b, n))
      (Parity.koszulSign R (D.par a) (D.par b) • (FreeAlgebra.ι R (b, n) * FreeAlgebra.ι R (a, m)) +
        Finsupp.linearCombination R (fun c => FreeAlgebra.ι R (c, m + n)) (D.lin a b) +
        algebraMap R _ (D.const a b m n))

/-- The algebra of modes. -/
def ModeAlg : Type _ := RingQuot D.Rel

namespace ModeAlg

/-- The mode algebra is a ring. -/
instance : Ring D.ModeAlg := inferInstanceAs (Ring (RingQuot D.Rel))
/-- The mode algebra is an algebra over `R`. -/
instance : Algebra R D.ModeAlg := inferInstanceAs (Algebra R (RingQuot D.Rel))

/-- The quotient map. -/
def quot : FreeAlgebra R (G × ℤ) →ₐ[R] D.ModeAlg := RingQuot.mkAlgHom R D.Rel

/-- The generator `a₍ₘ₎`. -/
def mode (a : G) (m : ℤ) : D.ModeAlg := quot D (FreeAlgebra.ι R (a, m))

/-- The commutation relations of the modes. -/
theorem mode_mul (a b : G) (m n : ℤ) : mode D a m * mode D b n =
    Parity.koszulSign R (D.par a) (D.par b) • (mode D b n * mode D a m) +
      Finsupp.linearCombination R (fun c => mode D c (m + n)) (D.lin a b) +
      algebraMap R _ (D.const a b m n) := by
  have h : quot D _ = quot D _ := RingQuot.mkAlgHom_rel R (Rel.comm (D := D) a b m n)
  rw [map_mul, map_add, map_add, map_smul, map_mul, AlgHom.commutes, map_linComb] at h
  exact h

/-- Induction principle for the mode algebra. -/
theorem induction {P : D.ModeAlg → Prop} (hR : ∀ r : R, P (algebraMap R _ r))
    (hmode : ∀ a m, P (mode D a m)) (hmul : ∀ u v, P u → P v → P (u * v))
    (hadd : ∀ u v, P u → P v → P (u + v)) (u : D.ModeAlg) : P u := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R D.Rel u
  change P (quot D x)
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact hR r
  | grade1 x => exact hmode x.1 x.2
  | mul x y hx hy => rw [map_mul]; exact hmul _ _ hx hy
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

variable {D} in
/-- Algebra homomorphisms out of the mode algebra are equal if they agree on the modes. -/
theorem hom_ext {B : Type*} [Ring B] [Algebra R B] {f g : D.ModeAlg →ₐ[R] B}
    (h : ∀ a m, f (mode D a m) = g (mode D a m)) (u : D.ModeAlg) : f u = g u := by
  induction u using induction with
  | hR r => rw [AlgHom.commutes, AlgHom.commutes]
  | hmode a m => exact h a m
  | hmul u v hu hv => rw [map_mul, map_mul, hu, hv]
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]

section Lift

variable {B : Type*} [Ring B] [Algebra R B] (f : G → ℤ → B)

/-- The relations of the mode algebra for a family in an algebra. -/
def Satisfies : Prop := ∀ (a b : G) (m n : ℤ), f a m * f b n =
  Parity.koszulSign R (D.par a) (D.par b) • (f b n * f a m) +
    Finsupp.linearCombination R (fun c => f c (m + n)) (D.lin a b) + algebraMap R _ (D.const a b m n)

variable {D f}

/-- The universal property of the mode algebra. -/
def lift (h : Satisfies D f) : D.ModeAlg →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun x : G × ℤ => f x.1 x.2, by
    rintro _ _ ⟨a, b, m, n⟩
    rw [map_mul, map_add, map_add, map_smul, map_mul, AlgHom.commutes, map_linComb]
    simp only [FreeAlgebra.lift_ι_apply]
    exact h a b m n⟩

/-- The value of `lift` on a mode. -/
@[simp] theorem lift_mode (h : Satisfies D f) (a : G) (m : ℤ) : lift h (mode D a m) = f a m :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end Lift

/-! ### Derivations -/

/-- The values `f a m` on the generators are compatible with the relations of the mode algebra. -/
def IsDer (f : G → ℤ → D.ModeAlg) : Prop := ∀ a b m n, f a m * mode D b n + mode D a m * f b n =
  Parity.koszulSign R (D.par a) (D.par b) • (f b n * mode D a m + mode D b n * f a m) +
    Finsupp.linearCombination R (fun c => f c (m + n)) (D.lin a b)

section Derivation

variable {D} {f : G → ℤ → D.ModeAlg} (hf : IsDer D f)

/-- `u ↦ (u, du)` as an algebra homomorphism to the dual numbers. -/
def derHom : D.ModeAlg →ₐ[R] DualNumbers D.ModeAlg :=
  lift (D := D) (f := fun a m => ⟨mode D a m, f a m⟩) <| by
    intro a b m n
    let sndLin : DualNumbers D.ModeAlg →ₗ[R] D.ModeAlg :=
      { toFun := DualNumbers.snd, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have h1 := map_linComb (DualNumbers.fstAlgHom (𝕜 := R))
      (fun c => (⟨mode D c (m + n), f c (m + n)⟩ : DualNumbers D.ModeAlg)) (D.lin a b)
    have h2 := map_linComb sndLin (fun c => (⟨mode D c (m + n), f c (m + n)⟩ : DualNumbers D.ModeAlg)) (D.lin a b)
    ext
    · exact (mode_mul D a b m n).trans (congrArg (fun x => _ • _ + x + _) h1.symm)
    · refine (hf a b m n).trans ((congrArg (fun x => _ • _ + x) h2.symm).trans ?_)
      exact (add_zero _).symm

/-- The first component of `derHom` is the identity. -/
private theorem derHom_fst (u : D.ModeAlg) : (derHom hf u).fst = u :=
  hom_ext (f := (DualNumbers.fstAlgHom (𝕜 := R)).comp (derHom hf)) (g := AlgHom.id R _)
    (fun a m => by
      change (derHom hf (mode D a m)).fst = mode D a m
      rw [derHom, lift_mode]) u

/-- The derivation with the values `f a m` on the generators. -/
def der : D.ModeAlg →ₗ[R] D.ModeAlg where
  toFun u := (derHom hf u).snd
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

/-- The value of the derivation `der` on a mode. -/
theorem der_mode (a : G) (m : ℤ) : der hf (mode D a m) = f a m := by
  change (derHom hf (mode D a m)).snd = _
  rw [derHom, lift_mode]

/-- `der` is a derivation. -/
theorem der_mul (u v : D.ModeAlg) : der hf (u * v) = der hf u * v + u * der hf v := by
  change (derHom hf (u * v)).snd = (derHom hf u).snd * v + u * (derHom hf v).snd
  rw [map_mul, DualNumbers.mul_snd, derHom_fst, derHom_fst]

/-- The derivation `der` annihilates the scalars. -/
theorem der_algebraMap (r : R) : der hf (algebraMap R _ r) = 0 := by
  change (derHom hf (algebraMap R _ r)).snd = 0
  rw [AlgHom.commutes]
  rfl

end Derivation

/-- The values `-m a₍ₘ₋₁₎` define a derivation. -/
theorem isDer_transl : IsDer D fun a m => -(m : R) • mode D a (m - 1) := by
  intro a b m n
  dsimp only
  rw [linComb_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, mode_mul D a b (m - 1) n,
    mode_mul D a b m (n - 1), show m - 1 + n = m + n - 1 by omega, show m + (n - 1) = m + n - 1 by omega]
  have h := congrArg (algebraMap R D.ModeAlg) (D.const_deriv a b m n)
  rw [map_add, map_mul, map_mul, map_zero, ← Algebra.smul_def, ← Algebra.smul_def] at h
  push_cast
  linear_combination (norm := module) -h

/-- The translation derivation `a₍ₘ₎ ↦ -m a₍ₘ₋₁₎`. -/
def deriv : D.ModeAlg →ₗ[R] D.ModeAlg := der (isDer_transl D)

/-- The derivation `deriv` maps `a₍ₘ₎` to `-m a₍ₘ₋₁₎`. -/
theorem deriv_mode (a : G) (m : ℤ) : deriv D (mode D a m) = -(m : R) • mode D a (m - 1) := der_mode _ a m

/-- `deriv` is a derivation. -/
theorem deriv_mul (u v : D.ModeAlg) : deriv D (u * v) = deriv D u * v + u * deriv D v := der_mul _ u v

/-- The derivation `deriv` annihilates the scalars. -/
theorem deriv_algebraMap (r : R) : deriv D (algebraMap R _ r) = 0 := der_algebraMap _ r

variable (R) in
/-- A degree function for which the relations are homogeneous. -/
structure IsDegree (δ : G → ℤ → R) : Prop where
  /-- The linear terms of the commutator of `a₍ₘ₎` and `b₍ₙ₎` have the degree `δ a m + δ b n`. -/
  lin : ∀ a b c m n, c ∈ (D.lin a b).support → δ c (m + n) = δ a m + δ b n
  /-- The constant term of the commutator of `a₍ₘ₎` and `b₍ₙ₎` has the degree zero. -/
  const : ∀ a b m n, (δ a m + δ b n) * D.const a b m n = 0

variable {D} in
/-- A degree function defines a derivation for which every mode `a₍ₘ₎` is an eigenvector with the eigenvalue
`δ a m`. -/
theorem IsDegree.isDer {δ : G → ℤ → R} (h : IsDegree R D δ) : IsDer D fun a m => δ a m • mode D a m := by
  intro a b m n
  have hl : Finsupp.linearCombination R (fun c => δ c (m + n) • mode D c (m + n)) (D.lin a b) =
      (δ a m + δ b n) • Finsupp.linearCombination R (fun c => mode D c (m + n)) (D.lin a b) := by
    rw [← linComb_smul, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun c hc => by rw [h.lin a b c m n hc]
  have hc := congrArg (algebraMap R D.ModeAlg) (h.const a b m n)
  rw [map_mul, map_zero, ← Algebra.smul_def] at hc
  dsimp only
  rw [hl, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, mode_mul D a b m n]
  linear_combination (norm := module) hc

/-! ### The parity automorphism -/

/-- The sign `(-1)^p`. -/
def _root_.VertexAlgebraTools.sgn (R : Type*) [Ring R] (p : Parity) : R := Parity.koszulSign R Parity.odd p

/-- The parity automorphism `a₍ₘ₎ ↦ (-1)^{|a|} a₍ₘ₎`. -/
def parityHom : D.ModeAlg →ₐ[R] D.ModeAlg :=
  lift (D := D) (f := fun a m => sgn R (D.par a) • mode D a m) <| by
    intro a b m n
    have hc : Finsupp.linearCombination R (fun c => sgn R (D.par c) • mode D c (m + n)) (D.lin a b) =
        (sgn R (D.par a) * sgn R (D.par b)) •
          Finsupp.linearCombination R (fun c => mode D c (m + n)) (D.lin a b) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun c hc => ?_
      rw [D.lin_par a b c hc, sgn, sgn, sgn, Parity.koszulSign_add_right, smul_comm]
    have hk : D.const a b m n = (sgn R (D.par a) * sgn R (D.par b)) * D.const a b m n := by
      cases h : D.par a + D.par b with
      | even => rw [sgn, sgn, ← Parity.koszulSign_add_right, h, Parity.koszulSign_even_right, one_mul]
      | odd => rw [D.const_par a b m n h, mul_zero]
    rw [hc, hk, map_mul, ← Algebra.smul_def, smul_mul_smul_comm, smul_mul_smul_comm, mode_mul D a b m n,
      mul_comm (sgn R (D.par b))]
    module

/-- The parity automorphism multiplies the modes of odd generators by `-1`. -/
theorem parityHom_mode (a : G) (m : ℤ) :
    parityHom D (mode D a m) = sgn R (D.par a) • mode D a m := lift_mode _ _ _

/-- The parity automorphism is an involution. -/
theorem parityHom_parityHom (u : D.ModeAlg) : parityHom D (parityHom D u) = u :=
  hom_ext (f := (parityHom D).comp (parityHom D)) (g := AlgHom.id R _) (fun a m => by
    change parityHom D (parityHom D (mode D a m)) = mode D a m
    rw [parityHom_mode, map_smul, parityHom_mode, smul_smul, sgn, Parity.koszulSign_mul_self,
      one_smul]) u

/-- The parity automorphism commutes with the derivation `deriv`. -/
theorem parityHom_deriv (u : D.ModeAlg) : parityHom D (deriv D u) = deriv D (parityHom D u) := by
  induction u using induction with
  | hR r => rw [deriv_algebraMap, map_zero, AlgHom.commutes, deriv_algebraMap]
  | hmode a m =>
    rw [deriv_mode, map_smul, parityHom_mode, parityHom_mode, map_smul, deriv_mode, smul_comm]
  | hmul u v hu hv => rw [deriv_mul, map_add, map_mul, map_mul, map_mul, deriv_mul, hu, hv]
  | hadd u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

end ModeAlg

end LinearOPE

end VertexAlgebraTools
