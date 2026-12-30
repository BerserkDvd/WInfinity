module

public import VertexAlgebraTools.Constructions.SuperQuotients
public import VertexAlgebraTools.Modules.Submodules

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Modules over a vertex superalgebra

The class `VertexModule` describes the modules over an even vertex algebra. This file contains the notion for a vertex
superalgebra `V`. A module over `V` is a space `M` with an operator `a₍ₙ₎` for every `a ∈ V` and `n ∈ ℤ`, linear in `a`,
such that `a₍ₙ₎v = 0` for large `n`, the vacuum acts by `|0⟩₍ₙ₎ = δ_{n,-1}`, and the Borcherds identity with the sign
`(-1)^{|a||b|}` holds for homogeneous `a` and `b` (`VertexSuperModule`). The operator `a₍ₙ₎` is written `S.act n a` for
a module structure `S`. A parity of the vectors of `M` is not part of the structure, because it does not occur in the
identity.

* `iterate_formula`, `comm_formula`: the formulas for the modes of `a₍ₖ₎b` and for the commutator of two modes.
* `normal_formula`: the special case of `a₍₋₁₎b`. `act_T`: the modes of the derivative, `(Ta)₍ₙ₎ = -n a₍ₙ₋₁₎`.
* `zero_act`: the zero modes of homogeneous elements are derivations of all products up to signs, that is
  `a₍₀₎(b₍ₘ₎v) = (a₍₀₎b)₍ₘ₎v + (-1)^{|a||b|} b₍ₘ₎(a₍₀₎v)`.
* `adjoint`, `comap`, `ofHom`: a vertex superalgebra is a module over itself, a module can be restricted along a
  homomorphism, and so a homomorphism `V → A` makes `A` a module over `V`.
* `ofSubmodule`, `quotient`: subspaces that are stable under all operators `a₍ₙ₎`, and the quotients by them.
* `descend`: if an ideal `I` of `V` acts by zero, then the module is a module over the quotient `V/I`.
* `toVertexModule`: a module over an even vertex algebra in the sense of this file is a module in the sense of
  `VertexModule`.

In these constructions the formulas for the operators hold by definition. An example of a module that is obtained in
this way is the cohomology of a BRST complex with coefficients, on which the BRST cohomology in the ghost number zero
acts (`BRST.ModuleStructure`).

*Sources.* De Sole and Kac, *Finite vs. affine W-algebras*, arXiv:math-ph/0511055v3, Definition 2.19 with `Γ = ℤ`. For
modules with a parity and a translation operator see H. Li, arXiv:hep-th/9406185v1, Definition 2.3.1. The convention to
forget the parity of the modules is also used by Arakawa, Dai and Song, arXiv:2610.34953v1, end of Section 1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-- **A module over a vertex superalgebra**: operators `act n a = a₍ₙ₎` on `M` with truncation, the vacuum axioms and
the Borcherds identity. -/
structure VertexSuperModule (R V M : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] [AddCommGroup M] [Module R M] where
  /-- The mode `a₍ₙ₎` of `a` as an operator on the module. -/
  act : ℤ → V →ₗ[R] Module.End R M
  /-- `a₍ₙ₎v = 0` for large `n`. -/
  truncation : ∀ (a : V) (v : M), ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → act n a v = 0
  /-- `|0⟩₍₋₁₎` is the identity. -/
  vac_neg_one : ∀ v : M, act (-1) (vac (𝕜 := R)) v = v
  /-- `|0⟩₍ₙ₎ = 0` for `n ≠ -1`. -/
  vac_ne : ∀ (n : ℤ) (v : M), n ≠ -1 → act n (vac (𝕜 := R)) v = 0
  /-- The Borcherds identity for homogeneous `a` and `b` of the parities `p` and `q`: `∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎v` is
  equal to `∑ⱼ (-1)ʲ C(k,j) (a₍ₘ₊ₖ₋ⱼ₎b₍ₙ₊ⱼ₎v - (-1)^{k + pq} b₍ₙ₊ₖ₋ⱼ₎a₍ₘ₊ⱼ₎v)`, for all integers `m`, `n`, `k`. The sums
  are over `j ≥ 0`, and only finitely many terms are not zero. -/
  borcherds : ∀ {p q : Parity} {a b : V} (v : M) (m n k : ℤ), proj (𝕜 := R) p a = a → proj (𝕜 := R) q b = b →
    finiteSum (fun j => genChoose (m : R) j • act (m + n - j) (prod (𝕜 := R) (k + j) a b) v) =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
        (act (m + k - j) a (act (n + j) b v) -
          (intSign R k * Parity.koszulSign R p q) • act (n + k - j) b (act (m + j) a v)))

namespace VertexSuperModule

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup M] [Module R M] (S : VertexSuperModule R V M)

/-! ### Consequences of the Borcherds identity -/

/-- `a₍ₖ₊ⱼ₎v = 0` for large natural numbers `j`. -/
theorem truncation_nat (a : V) (v : M) (k : ℤ) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → S.act (k + j) a v = 0 := by
  obtain ⟨N, hN⟩ := S.truncation a v
  exact ⟨(N - k).toNat, fun j hj => hN _ (by omega)⟩

variable {p q : Parity} {a b : V}

/-- **The iterate formula** for the modes of the product `a₍ₖ₎b` of two homogeneous vectors. -/
theorem iterate_formula (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) (v : M) (k n : ℤ) :
    S.act n (prod (𝕜 := R) k a b) v = finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
      (S.act (k - j) a (S.act (n + j) b v) -
        (intSign R k * Parity.koszulSign R p q) • S.act (n + k - j) b (S.act j a v))) := by
  have h := S.borcherds v 0 n k ha hb
  simp only [Int.cast_zero, zero_add] at h
  rw [← h, finiteSum_eq_single 0 fun j hj => ?_]
  · simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [genChoose_zero_succ, zero_smul]

/-- **The commutator formula** for the modes of two homogeneous vectors:
`a₍ₘ₎(b₍ₙ₎v) = (-1)^{|a||b|} b₍ₙ₎(a₍ₘ₎v) + ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎v`. -/
theorem comm_formula (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) (v : M) (m n : ℤ) :
    S.act m a (S.act n b v) = Parity.koszulSign R p q • S.act n b (S.act m a v) +
      finiteSum (fun j => genChoose (m : R) j • S.act (m + n - j) (prod (𝕜 := R) j a b) v) := by
  have h := S.borcherds v m n 0 ha hb
  simp only [zero_add, add_zero, intSign_zero, one_mul] at h
  rw [h, finiteSum_eq_single 0 fun j hj => ?_]
  · simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Int.cast_zero, genChoose_zero_succ, mul_zero, zero_smul]

/-- **Normal ordering**: `(a₍₋₁₎b)₍ₙ₎v = ∑ⱼ (a₍₋₁₋ⱼ₎(b₍ₙ₊ⱼ₎v) + (-1)^{|a||b|} b₍ₙ₋₁₋ⱼ₎(a₍ⱼ₎v))` for homogeneous `a`
and `b`. -/
theorem normal_formula (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) (n : ℤ) (v : M) :
    S.act n (prod (𝕜 := R) (-1) a b) v = finiteSum fun j => S.act (-1 - j) a (S.act (n + j) b v) +
      Parity.koszulSign R p q • S.act (n - 1 - j) b (S.act j a v) := by
  rw [S.iterate_formula ha hb]
  refine finiteSum_congr fun j => ?_
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    intSign_neg_one, neg_one_mul, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- The modes of the derivative of a homogeneous vector. This is the iterate formula for `Ta = a₍₋₂₎|0⟩`. -/
private theorem act_T_of_homog (ha : proj (𝕜 := R) p a = a) (n : ℤ) (v : M) :
    S.act n (T (𝕜 := R) a) v = -(n : R) • S.act (n - 1) a v := by
  have hc : ∀ j : ℕ, (-1 : R) ^ j * genChoose ((-2 : ℤ) : R) j = (j : R) + 1 := fun j => by
    have e : (j : R) - ((-2 : ℤ) : R) - 1 = ((j + 1 : ℕ) : R) := by push_cast; ring
    rw [genChoose_neg, e, genChoose_natCast, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hs : intSign R (-2) = 1 := by simp [intSign]
  rw [← prod_neg_two_vac, S.iterate_formula ha (proj_vac (𝕜 := R))]
  simp only [hc, hs, Parity.koszulSign_even_right, one_mul, one_smul]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · -- only `|0⟩₍ₙ₊ⱼ₎` with `j = -1 - n` contributes
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
    rw [finiteSum_eq_single r fun j hj => by
      rw [S.vac_ne _ _ (by omega), S.vac_ne _ _ (by omega), map_zero, sub_zero, smul_zero]]
    rw [show (-1 : ℤ) - r + r = -1 by ring, S.vac_neg_one, S.vac_ne _ _ (by omega), sub_zero,
      show (-2 : ℤ) - r = -1 - r - 1 by ring]
    congr 1
    push_cast; ring
  · rw [finiteSum_eq_zero fun j => by
      rw [S.vac_ne _ _ (by omega), S.vac_ne _ _ (by omega), map_zero, sub_zero, smul_zero]]
    rw [Int.cast_zero, neg_zero, zero_smul]
  · -- only `|0⟩₍ₙ₋₂₋ⱼ₎` with `j = n - 1` contributes
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = (r : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [finiteSum_eq_single r fun j hj => by
      rw [S.vac_ne _ _ (by omega), S.vac_ne _ _ (by omega), map_zero, sub_zero, smul_zero]]
    rw [show (r : ℤ) + 1 + -2 - r = -1 by ring, S.vac_neg_one, S.vac_ne _ _ (by omega), map_zero, zero_sub, smul_neg,
      ← neg_smul, add_sub_cancel_right]
    push_cast; rfl

/-- **The modes of the derivative**: `(Ta)₍ₙ₎v = -n a₍ₙ₋₁₎v`, for the translation operator `T`. -/
theorem act_T (n : ℤ) (a : V) (v : M) : S.act n (T (𝕜 := R) a) v = -(n : R) • S.act (n - 1) a v := by
  rw [← proj_add (𝕜 := R) a, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add,
    S.act_T_of_homog (proj_self (𝕜 := R) _ _), S.act_T_of_homog (proj_self (𝕜 := R) _ _)]

/-- Two module structures on the same space are equal, if all modes agree. -/
theorem ext_act {S S' : VertexSuperModule R V M} (h : ∀ n x v, S.act n x v = S'.act n x v) : S = S' := by
  obtain ⟨act, _, _, _, _⟩ := S
  obtain ⟨act', _, _, _, _⟩ := S'
  obtain rfl : act = act' := funext fun n => LinearMap.ext fun x => LinearMap.ext fun v => h n x v
  rfl

/-! ### Zero modes -/

/-- **The zero mode of a homogeneous element is a derivation** of the products with the elements of a module, up to a
sign: `a₍₀₎(b₍ₘ₎v) = (a₍₀₎b)₍ₘ₎v + (-1)^{|a||b|} b₍ₘ₎(a₍₀₎v)`. -/
theorem zero_act (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) (m : ℤ) (v : M) :
    S.act 0 a (S.act m b v) =
      S.act m (prod (𝕜 := R) 0 a b) v + Parity.koszulSign R p q • S.act m b (S.act 0 a v) := by
  rw [S.comm_formula ha hb, add_comm, finiteSum_eq_single 0 fun j hj => ?_]
  · rw [Nat.cast_zero, genChoose_zero_right, one_smul, zero_add, sub_zero]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Int.cast_zero, genChoose_zero_succ, zero_smul]

/-- **The zero mode of an even element** `a` is a derivation: `a₍₀₎(b₍ₘ₎v) = (a₍₀₎b)₍ₘ₎v + b₍ₘ₎(a₍₀₎v)` for all `b`. -/
theorem even_zero_act (ha : proj (𝕜 := R) Parity.even a = a) (b : V) (m : ℤ) (v : M) :
    S.act 0 a (S.act m b v) = S.act m (prod (𝕜 := R) 0 a b) v + S.act m b (S.act 0 a v) := by
  conv_lhs => rw [← proj_add (𝕜 := R) b]
  conv_rhs => rw [← proj_add (𝕜 := R) b]
  simp only [map_add, LinearMap.add_apply, S.zero_act ha (proj_self (𝕜 := R) _ b), Parity.koszulSign_even_left,
    one_smul]
  abel

/-- **The zero mode of an odd element** `a`: `a₍₀₎(b₍ₘ₎v) = (a₍₀₎b)₍ₘ₎v + (b₀ - b₁)₍ₘ₎(a₍₀₎v)`, where `b₀` and `b₁`
are the even and the odd part of `b`. -/
theorem odd_zero_act (ha : proj (𝕜 := R) Parity.odd a = a) (b : V) (m : ℤ) (v : M) :
    S.act 0 a (S.act m b v) = S.act m (prod (𝕜 := R) 0 a b) v +
      S.act m (proj (𝕜 := R) Parity.even b - proj (𝕜 := R) Parity.odd b) (S.act 0 a v) := by
  conv_lhs => rw [← proj_add (𝕜 := R) b]
  conv_rhs => arg 1; rw [← proj_add (𝕜 := R) b]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, S.zero_act ha (proj_self (𝕜 := R) _ b),
    Parity.koszulSign_even_right, Parity.koszulSign_odd_odd, one_smul, neg_smul]
  abel

/-- If the zero mode of a homogeneous element `a` annihilates `b` and `v`, then it annihilates the products `b₍ₘ₎v`. -/
theorem zero_act_eq_zero (ha : proj (𝕜 := R) p a = a) (hb : prod (𝕜 := R) 0 a b = 0) {v : M} (hv : S.act 0 a v = 0)
    (m : ℤ) : S.act 0 a (S.act m b v) = 0 := by
  have h : ∀ r, S.act 0 a (S.act m (proj (𝕜 := R) r b) v) = 0 := fun r => by
    rw [S.zero_act ha (proj_self r b), zeroMode_proj ha, hb, hv, map_zero, map_zero, map_zero, LinearMap.zero_apply,
      smul_zero, add_zero]
  rw [← proj_add (𝕜 := R) b, map_add, LinearMap.add_apply, map_add, h, h, add_zero]

/-! ### Finite sums in the Borcherds identity -/

/-- On the left side of the Borcherds identity, only finitely many terms are not zero. -/
private theorem left_support (a b : V) (v : M) (m n k : ℤ) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
    genChoose (m : R) j • S.act (m + n - j) (prod (𝕜 := R) (k + j) a b) v = 0 := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation_nat (𝕜 := R) a b k
  exact ⟨N, fun j hj => by rw [hN j hj, map_zero, LinearMap.zero_apply, smul_zero]⟩

/-- On the right side of the Borcherds identity, only finitely many terms are not zero. -/
private theorem right_support (a b : V) (v : M) (m n k : ℤ) (c : R) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
    ((-1 : R) ^ j * genChoose (k : R) j) • (S.act (m + k - j) a (S.act (n + j) b v) -
      c • S.act (n + k - j) b (S.act (m + j) a v)) = 0 := by
  obtain ⟨N₁, h₁⟩ := S.truncation_nat b v n
  obtain ⟨N₂, h₂⟩ := S.truncation_nat a v m
  exact ⟨N₁ + N₂, fun j hj => by
    rw [h₁ j (by omega), h₂ j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]⟩

/-! ### Restriction along homomorphisms -/

variable (R V) in
/-- **The adjoint module**: a vertex superalgebra as a module over itself. -/
def adjoint : VertexSuperModule R V V where
  act n := prod (𝕜 := R) n
  truncation := VertexSuperAlgebra.truncation (𝕜 := R)
  vac_neg_one := VertexSuperAlgebra.vac_neg_one (𝕜 := R)
  vac_ne := vac_prod_ne (𝕜 := R)
  borcherds := VertexSuperAlgebra.borcherds (𝕜 := R)

variable {V' : Type*} [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V']

/-- **Restriction** of a module along a homomorphism `f`: the operator `a₍ₙ₎` is `f(a)₍ₙ₎`. -/
def comap (S : VertexSuperModule R V' M) (f : VertexAlgHom R V V') : VertexSuperModule R V M where
  act n := (S.act n).comp f.toLinearMap
  truncation a v := S.truncation (f a) v
  vac_neg_one v := by
    change S.act (-1) (f (vac (𝕜 := R))) v = v
    rw [f.map_vac, S.vac_neg_one]
  vac_ne n v hn := by
    change S.act n (f (vac (𝕜 := R))) v = 0
    rw [f.map_vac, S.vac_ne n v hn]
  borcherds {p q a b} v m n k ha hb := by
    have h := S.borcherds v m n k (a := f a) (b := f b) (by rw [← f.map_proj, ha]) (by rw [← f.map_proj, hb])
    simp only [← f.map_prod] at h
    exact h

/-- The operators of the restriction. -/
@[simp] theorem comap_act (S : VertexSuperModule R V' M) (f : VertexAlgHom R V V') (n : ℤ) (a : V) :
    (S.comap f).act n a = S.act n (f a) := rfl

/-- **A homomorphism `f : V → V'` of vertex superalgebras makes `V'` a module over `V`**: `a₍ₙ₎v = f(a)₍ₙ₎v`. -/
def ofHom (f : VertexAlgHom R V V') : VertexSuperModule R V V' := (adjoint R V').comap f

/-- The operators of the module that is defined by a homomorphism. -/
@[simp] theorem ofHom_act (f : VertexAlgHom R V V') (n : ℤ) (a : V) (v : V') :
    (ofHom f).act n a v = prod (𝕜 := R) n (f a) v := rfl

/-! ### Stable subspaces and quotients -/

variable {N : Submodule R M} (hN : ∀ (n : ℤ) (a : V), ∀ x ∈ N, S.act n a x ∈ N)

/-- **The module structure on a subspace that is stable under all operators `a₍ₙ₎`.** -/
def ofSubmodule : VertexSuperModule R V N where
  act n :=
    { toFun := fun a => (S.act n a).restrict (hN n a)
      map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp)
      map_smul' := fun c a => LinearMap.ext fun x => Subtype.ext (by simp) }
  truncation a x := by
    obtain ⟨K, hK⟩ := S.truncation a (x : M)
    exact ⟨K, fun n hn => Subtype.ext (hK n hn)⟩
  vac_neg_one x := Subtype.ext (S.vac_neg_one (x : M))
  vac_ne n x hn := Subtype.ext (S.vac_ne n (x : M) hn)
  borcherds x m n k ha hb := N.subtype_injective (by
    rw [map_finiteSum_of_injective _ N.subtype_injective, map_finiteSum_of_injective _ N.subtype_injective]
    exact S.borcherds (x : M) m n k ha hb)

/-- The operators of a stable subspace are the restrictions of the operators of the module. -/
@[simp] theorem coe_ofSubmodule_act (n : ℤ) (a : V) (x : N) : ((S.ofSubmodule hN).act n a x : M) = S.act n a (x : M) :=
  rfl

/-- **The module structure on the quotient by a stable subspace.** -/
def quotient : VertexSuperModule R V (M ⧸ N) where
  act n :=
    { toFun := fun a => N.mapQ N (S.act n a) (hN n a)
      map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
      map_smul' := fun c a => Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp) }
  truncation a y := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    obtain ⟨K, hK⟩ := S.truncation a x
    exact ⟨K, fun n hn => (congrArg N.mkQ (hK n hn)).trans (map_zero _)⟩
  vac_neg_one y := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact congrArg N.mkQ (S.vac_neg_one x)
  vac_ne n y hn := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact (congrArg N.mkQ (S.vac_ne n x hn)).trans (map_zero _)
  borcherds {p q a b} y m n k ha hb := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact (map_finiteSum N.mkQ (S.left_support a b x m n k)).symm.trans
      ((congrArg N.mkQ (S.borcherds x m n k ha hb)).trans (map_finiteSum N.mkQ (S.right_support a b x m n k _)))

/-- The operators of a quotient are induced by the operators of the module. -/
theorem quotient_act_mkQ (n : ℤ) (a : V) (x : M) :
    (S.quotient hN).act n a (N.mkQ x) = N.mkQ (S.act n a x) := rfl

/-! ### Ideals that act by zero -/

/-- **If an ideal `I` of `V` acts by zero, then the module is a module over the quotient `V/I`.** -/
def descend (I : SuperIdeal R V) (hI : ∀ (n : ℤ), ∀ a ∈ I.carrier, S.act n a = 0) :
    letI := I.quotient; VertexSuperModule R (V ⧸ I.carrier) M :=
  letI := I.quotient
  { act := fun n => I.carrier.liftQ (S.act n) (hI n)
    truncation := by rintro ⟨a⟩ v; exact S.truncation a v
    vac_neg_one := S.vac_neg_one
    vac_ne := S.vac_ne
    borcherds := by
      rintro p q ⟨a⟩ ⟨b⟩ v m n k ha hb
      -- replace `a` and `b` by homogeneous vectors
      change I.carrier.mkQ (proj (𝕜 := R) p a) = I.carrier.mkQ a at ha
      change I.carrier.mkQ (proj (𝕜 := R) q b) = I.carrier.mkQ b at hb
      change finiteSum (fun j => genChoose (m : R) j • I.carrier.liftQ (S.act (m + n - j)) (hI _)
          (I.quotProd (k + j) (I.carrier.mkQ a) (I.carrier.mkQ b)) v) =
        finiteSum fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
          (I.carrier.liftQ (S.act (m + k - j)) (hI _) (I.carrier.mkQ a)
              (I.carrier.liftQ (S.act (n + j)) (hI _) (I.carrier.mkQ b) v) -
            (intSign R k * Parity.koszulSign R p q) • I.carrier.liftQ (S.act (n + k - j)) (hI _) (I.carrier.mkQ b)
              (I.carrier.liftQ (S.act (m + j)) (hI _) (I.carrier.mkQ a) v))
      rw [← ha, ← hb]
      exact S.borcherds v m n k (proj_self (𝕜 := R) p a) (proj_self (𝕜 := R) q b) }

/-- The class of `a` in the quotient by the ideal acts like `a`. -/
theorem descend_act (I : SuperIdeal R V) (hI : ∀ (n : ℤ), ∀ a ∈ I.carrier, S.act n a = 0) (n : ℤ) (a : V) :
    letI := I.quotient; (S.descend I hI).act n (I.carrier.mkQ a) = S.act n a := rfl

/-! ### Even vertex algebras -/

/-- **A module over an even vertex algebra** in the sense of this file is a module in the sense of `VertexModule`. This
is a definition and not an instance. -/
@[reducible] def toVertexModule {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    (S : VertexSuperModule R V M) : VertexModule R V M where
  act := S.act
  truncation := S.truncation
  vac_neg_one := S.vac_neg_one
  vac_ne := S.vac_ne
  borcherds a b v m n k := by
    have h := S.borcherds v m n k (VertexAlgebra.proj_even_eq a) (VertexAlgebra.proj_even_eq b)
    simpa only [Parity.koszulSign_even_left, mul_one] using h

/-- The operators do not change. -/
theorem toVertexModule_act {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    (S : VertexSuperModule R V M) (n : ℤ) (a : V) : S.toVertexModule.act n a = S.act n a := rfl

end VertexSuperModule

end VertexAlgebraTools
