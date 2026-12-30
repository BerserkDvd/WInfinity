module

public import VertexAlgebraTools.Constructions.SuperTensorProducts
public import VertexAlgebraTools.Basic.ConformalVectors
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two factors of a tensor product, and its conformal vector

Let `V` and `W` be vertex superalgebras over a commutative `ℚ`-algebra `𝕜`, and let `V ⊗ W` be the vertex superalgebra
of `VertexAlgebraTools.Constructions.SuperTensorProducts`. This file describes the two factors inside `V ⊗ W`, and the
conformal vector.

* `tensor_prod_vac_right_tmul`: the modes of `a ⊗ |0⟩` act on the first factor, `(a ⊗ |0⟩)₍ₙ₎(c ⊗ d) = a₍ₙ₎c ⊗ d`.
* `tensor_prod_vac_left_homog_tmul`: the modes of `|0⟩ ⊗ b` act on the second factor, up to a sign:
  `(|0⟩ ⊗ b)₍ₙ₎(c ⊗ d) = (-1)^{|b||c|} c ⊗ b₍ₙ₎d` if `b` and `c` have the parities `|b|` and `|c|`. For even `b` there
  is no sign, and `c` is arbitrary (`tensor_prod_vac_left_even_tmul`).
* `tensor_prod_left_right_nonneg`: `(a ⊗ |0⟩)₍ₙ₎(|0⟩ ⊗ b) = 0` for `n ≥ 0`. The two factors have no singular operator
  products with each other. The other order is in `tensor_prod_right_left_even_nonneg`, for even `b`.
* `tensorInlHom`, `tensorInrHom`: the maps `a ↦ a ⊗ |0⟩` and `b ↦ |0⟩ ⊗ b` are homomorphisms of vertex superalgebras
  from `V` and from `W` to `V ⊗ W`.
* `tensorVirasoro`: if `ω_V` and `ω_W` are conformal vectors of `V` and `W` with the central charges `c_V` and `c_W`,
  then `ω_V ⊗ |0⟩ + |0⟩ ⊗ ω_W` is a conformal vector of `V ⊗ W` with the central charge `c_V + c_W`.

The product `(a ⊗ b)₍ₙ₎(c ⊗ d)` is a sum over the modes of `a` and `b`. If `a` or `b` is the vacuum, only one term is
left, since `|0⟩₍ₖ₎ = 0` for `k ≠ -1`. This gives the formulas for the modes, and the other statements follow from them.

The file does not state that the two homomorphisms are injective. The universal property of the tensor product is proved
in `VertexAlgebraTools.Constructions.TensorUniversalProperty` for even vertex algebras.

*Source.* The conformal vector: I. B. Frenkel, Y.-Z. Huang and J. Lepowsky, *On axiomatic approaches to vertex operator
algebras and modules*, Mem. Amer. Math. Soc. 104, no. 494 (1993), section 2.5.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct BigOperators

namespace VertexAlgebraTools

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

section TensorHelpers

variable {V W : Type*}
  [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]

@[simp]
theorem tensor_vac_eq :
    VertexSuperAlgebra.vac (𝕜 := 𝕜) (V := V ⊗[𝕜] W) =
      VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜) := rfl

@[simp]
theorem tensor_T_tmul (a : V) (b : W) :
    VertexSuperAlgebra.T (𝕜 := 𝕜) (a ⊗ₜ[𝕜] b) =
      (VertexSuperAlgebra.T (𝕜 := 𝕜) a) ⊗ₜ[𝕜] b +
        a ⊗ₜ[𝕜] (VertexSuperAlgebra.T (𝕜 := 𝕜) b) := rfl

@[simp]
theorem tensor_prod_tmul (n : ℤ) (a : V) (b : W) (c : V) (d : W) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (a ⊗ₜ[𝕜] b) (c ⊗ₜ[𝕜] d) =
      tensorProdPure (𝕜 := 𝕜) n a b c d := rfl

/-- The modes of `a ⊗ |0⟩` act on the first factor: `(a ⊗ |0⟩)₍ₙ₎(c ⊗ d) = a₍ₙ₎c ⊗ d` for all `a`, `c` and `d` and all
integers `n`. -/
theorem tensor_prod_vac_right_tmul (n : ℤ) (a c : V) (d : W) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜)) (c ⊗ₜ[𝕜] d) =
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) n a c) ⊗ₜ[𝕜] d := by
  rw [tensor_prod_tmul, tensorProdPure_eq_sum_Icc (A := n) (B := n)]
  · simp only [Finset.Icc_self, Finset.sum_singleton, tensorProdTerm,
      show n - 1 - n = -1 by omega, VertexSuperAlgebra.vac_neg_one,
      VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.proj_odd_vac, sub_zero,
      ← TensorProduct.add_tmul, ← map_add, VertexSuperAlgebra.proj_add]
  · intro r hr
    apply tensorProdTerm_eq_zero_of_right
    · rw [VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.vac_prod_ne _ d (by omega)]
    · rw [VertexSuperAlgebra.proj_odd_vac, map_zero, LinearMap.zero_apply]
  · intro r hr
    apply tensorProdTerm_eq_zero_of_right
    · rw [VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.vac_prod_ne _ d (by omega)]
    · rw [VertexSuperAlgebra.proj_odd_vac, map_zero, LinearMap.zero_apply]

/-- For even `b` the modes of `|0⟩ ⊗ b` act on the second factor: `(|0⟩ ⊗ b)₍ₙ₎(c ⊗ d) = c ⊗ b₍ₙ₎d` for all `c` and `d`
and all integers `n`. -/
theorem tensor_prod_vac_left_even_tmul (n : ℤ) {b : W}
    (hb : VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b = b) (c : V) (d : W) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b) (c ⊗ₜ[𝕜] d) =
      c ⊗ₜ[𝕜] (VertexSuperAlgebra.prod (𝕜 := 𝕜) n b d) := by
  have hb_odd : VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b = 0 :=
    VertexSuperAlgebra.proj_eq_zero_of_homog (by decide) hb
  rw [tensor_prod_tmul, tensorProdPure_eq_sum_Icc (A := -1) (B := -1)]
  · simp only [Finset.Icc_self, Finset.sum_singleton, tensorProdTerm,
      show n - 1 - -1 = n by omega, VertexSuperAlgebra.vac_neg_one, hb, hb_odd, sub_zero,
      ← TensorProduct.add_tmul, VertexSuperAlgebra.proj_add]
  · intro r hr
    apply tensorProdTerm_eq_zero_of_left
    · exact VertexSuperAlgebra.vac_prod_ne r _ (by omega)
    · exact VertexSuperAlgebra.vac_prod_ne r _ (by omega)
  · intro r hr
    apply tensorProdTerm_eq_zero_of_left
    · exact VertexSuperAlgebra.vac_prod_ne r _ (by omega)
    · exact VertexSuperAlgebra.vac_prod_ne r _ (by omega)

/-- The modes of `|0⟩ ⊗ b` act on the second factor up to a sign: if `b` and `c` are even or odd, with the parities
`|b|` and `|c|`, then `(|0⟩ ⊗ b)₍ₙ₎(c ⊗ d) = (-1)^{|b||c|} c ⊗ b₍ₙ₎d` for all `d` and all integers `n`. -/
theorem tensor_prod_vac_left_homog_tmul (n : ℤ) {pb pc : Parity} {b : W} {c : V}
    (hb : VertexSuperAlgebra.proj (𝕜 := 𝕜) pb b = b)
    (hc : VertexSuperAlgebra.proj (𝕜 := 𝕜) pc c = c) (d : W) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b) (c ⊗ₜ[𝕜] d) =
      Parity.koszulSign 𝕜 pb pc • (c ⊗ₜ[𝕜] (VertexSuperAlgebra.prod (𝕜 := 𝕜) n b d)) := by
  rw [tensor_prod_tmul, tensorProdPure_eq_sum_Icc (A := -1) (B := -1)]
  · simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [tensorProdTerm_homog n (-1) hb hc, VertexSuperAlgebra.vac_neg_one,
      show n - 1 - -1 = n by omega]
  · intro r hr
    apply tensorProdTerm_eq_zero_of_left
    · exact VertexSuperAlgebra.vac_prod_ne r _ (by omega)
    · exact VertexSuperAlgebra.vac_prod_ne r _ (by omega)
  · intro r hr
    apply tensorProdTerm_eq_zero_of_left
    · exact VertexSuperAlgebra.vac_prod_ne r _ (by omega)
    · exact VertexSuperAlgebra.vac_prod_ne r _ (by omega)

/-- The two factors have no singular operator products with each other: `(a ⊗ |0⟩)₍ₙ₎(|0⟩ ⊗ b) = 0` for all `n ≥ 0`, all
`a ∈ V` and all `b ∈ W`. -/
theorem tensor_prod_left_right_nonneg {n : ℤ} (hn : 0 ≤ n) (a : V) (b : W) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n
      (a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜))
      (VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b) = 0 := by
  rw [tensor_prod_vac_right_tmul, VertexSuperAlgebra.prod_vac_nonneg n a hn, TensorProduct.zero_tmul]

/-- The two factors have no singular operator products with each other, in the other order: `(|0⟩ ⊗ b)₍ₙ₎(a ⊗ |0⟩) = 0`
for all `n ≥ 0`, all `a ∈ V` and all even `b ∈ W`. -/
theorem tensor_prod_right_left_even_nonneg {n : ℤ} (hn : 0 ≤ n) (a : V) {b : W}
    (hb : VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b = b) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n
      (VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b)
      (a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜)) = 0 := by
  rw [tensor_prod_vac_left_even_tmul n hb, VertexSuperAlgebra.prod_vac_nonneg n b hn,
    TensorProduct.tmul_zero]

/-- The map `a ↦ a ⊗ |0⟩` as a homomorphism of vertex superalgebras from `V` to `V ⊗ W`. -/
def tensorInlHom : VertexAlgHom 𝕜 V (V ⊗[𝕜] W) where
  toLinearMap :=
    { toFun := fun a => a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜)
      map_add' := fun a₁ a₂ => TensorProduct.add_tmul a₁ a₂ _
      map_smul' := fun c a => TensorProduct.smul_tmul' c a _ }
  map_proj' p a := by
    cases p
    · change VertexSuperAlgebra.proj Parity.even a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜) =
        tensorProj Parity.even (a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜))
      simp [VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.proj_odd_vac]
    · change VertexSuperAlgebra.proj Parity.odd a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜) =
        tensorProj Parity.odd (a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜))
      simp [VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.proj_odd_vac]
  map_vac' := rfl
  map_T' a := by
    change VertexSuperAlgebra.T a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜) =
      VertexSuperAlgebra.T a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜) +
        a ⊗ₜ[𝕜] VertexSuperAlgebra.T (VertexSuperAlgebra.vac (𝕜 := 𝕜))
    rw [VertexSuperAlgebra.T_vac, TensorProduct.tmul_zero, add_zero]
  map_prod' n a b := by
    change VertexSuperAlgebra.prod n a b ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜) =
      VertexSuperAlgebra.prod n (a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜))
        (b ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜))
    exact (tensor_prod_vac_right_tmul n a b _).symm

/-- The map `b ↦ |0⟩ ⊗ b` as a homomorphism of vertex superalgebras from `W` to `V ⊗ W`. -/
def tensorInrHom : VertexAlgHom 𝕜 W (V ⊗[𝕜] W) where
  toLinearMap :=
    { toFun := fun b => VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b
      map_add' := fun b₁ b₂ => TensorProduct.tmul_add _ b₁ b₂
      map_smul' := fun c b => by simp [TensorProduct.tmul_smul] }
  map_proj' p b := by
    cases p
    · change VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] VertexSuperAlgebra.proj Parity.even b =
        tensorProj Parity.even (VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b)
      simp [VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.proj_odd_vac]
    · change VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] VertexSuperAlgebra.proj Parity.odd b =
        tensorProj Parity.odd (VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b)
      simp [VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.proj_odd_vac]
  map_vac' := rfl
  map_T' b := by
    change VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] VertexSuperAlgebra.T b =
      VertexSuperAlgebra.T (VertexSuperAlgebra.vac (𝕜 := 𝕜)) ⊗ₜ[𝕜] b +
        VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] VertexSuperAlgebra.T b
    rw [VertexSuperAlgebra.T_vac, TensorProduct.zero_tmul, zero_add]
  map_prod' n a b := by
    change VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] VertexSuperAlgebra.prod n a b =
      VertexSuperAlgebra.prod n (VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] a)
        (VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b)
    have hsplit : a = VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a +
        VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a := (VertexSuperAlgebra.proj_add a).symm
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add]
    rw [tensor_prod_vac_left_homog_tmul n (VertexSuperAlgebra.proj_self Parity.even a)
        (VertexSuperAlgebra.proj_vac (𝕜 := 𝕜)),
      tensor_prod_vac_left_homog_tmul n (VertexSuperAlgebra.proj_self Parity.odd a)
        (VertexSuperAlgebra.proj_vac (𝕜 := 𝕜))]
    simp

@[simp]
theorem tensorInlHom_apply (a : V) :
    tensorInlHom (𝕜 := 𝕜) (W := W) a = a ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜) := rfl

@[simp]
theorem tensorInrHom_apply (b : W) :
    tensorInrHom (𝕜 := 𝕜) (V := V) b = VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b := rfl

/-- The conformal vector `ω_V ⊗ |0⟩ + |0⟩ ⊗ ω_W` of the tensor product `V ⊗ W`, for conformal vectors `ω_V` of `V` and
`ω_W` of `W`. Its central charge is the sum of the central charges of `ω_V` and `ω_W`. -/
def tensorVirasoro (virV : VirasoroElement 𝕜 V) (virW : VirasoroElement 𝕜 W) :
    VirasoroElement 𝕜 (V ⊗[𝕜] W) where
  omega := virV.omega ⊗ₜ[𝕜] VertexSuperAlgebra.vac (𝕜 := 𝕜) +
    VertexSuperAlgebra.vac (𝕜 := 𝕜) ⊗ₜ[𝕜] virW.omega
  centralCharge := virV.centralCharge + virW.centralCharge
  omega_even := by
    rw [map_add, ← tensorInlHom_apply, ← tensorInrHom_apply,
      ← (tensorInlHom (𝕜 := 𝕜) (W := W)).map_proj, ← (tensorInrHom (𝕜 := 𝕜) (V := V)).map_proj,
      virV.omega_even, virW.omega_even]
  L_neg_one_eq_T x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [map_add, LinearMap.add_apply, tensor_prod_vac_right_tmul,
        tensor_prod_vac_left_even_tmul 0 virW.omega_even,
        virV.L_neg_one_eq_T, virW.L_neg_one_eq_T, tensor_T_tmul]
    | add x y hx hy =>
      rw [map_add _ x y, hx, hy, map_add]
  omega_zero := by
    simp only [map_add, LinearMap.add_apply,
      tensor_prod_vac_right_tmul, tensor_prod_vac_left_even_tmul 0 virW.omega_even,
      VertexSuperAlgebra.prod_vac_nonneg 0 _ (le_refl 0), TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add, virV.omega_zero, virW.omega_zero,
      tensor_T_tmul, VertexSuperAlgebra.T_vac]
  omega_one := by
    simp only [map_add, LinearMap.add_apply,
      tensor_prod_vac_right_tmul, tensor_prod_vac_left_even_tmul 1 virW.omega_even,
      VertexSuperAlgebra.prod_vac_nonneg 1 _ (by omega), TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add, virV.omega_one, virW.omega_one,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
  omega_two := by
    simp only [map_add, LinearMap.add_apply,
      tensor_prod_vac_right_tmul, tensor_prod_vac_left_even_tmul 2 virW.omega_even,
      VertexSuperAlgebra.prod_vac_nonneg 2 _ (by omega), TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, virV.omega_two, virW.omega_two]
  omega_three := by
    simp only [map_add, LinearMap.add_apply,
      tensor_prod_vac_right_tmul, tensor_prod_vac_left_even_tmul 3 virW.omega_even,
      VertexSuperAlgebra.prod_vac_nonneg 3 _ (by omega), TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add, virV.omega_three, virW.omega_three,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, tensor_vac_eq, ← TensorProduct.add_tmul,
      ← add_smul]
    congr 2; ring
  omega_ge_four n hn := by
    simp only [map_add, LinearMap.add_apply,
      tensor_prod_vac_right_tmul, tensor_prod_vac_left_even_tmul n virW.omega_even,
      VertexSuperAlgebra.prod_vac_nonneg n _ (by omega), TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, virV.omega_ge_four n hn,
      virW.omega_ge_four n hn]

end TensorHelpers

end VertexAlgebraTools
