module

public import VertexAlgebraTools.Constructions.SuperTensorInclusions
public import VertexAlgebraTools.OperatorProducts.Basis
public import VertexAlgebraTools.Algebra.TensorFamilies
public import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# The vacuum expectation value of a vertex algebra that is given by operator products

Let `D` be a list of operator products `a(z)b(w) ~ β_ab/(z - w)² + (∑_c f_ab^c c(w) + γ_ab)/(z - w)` with numbers
`β_ab`, `γ_ab`, `f_ab^c` (`LinearOPE`). There are no poles of higher order, so the Virasoro algebra is not of this form.
Let `D` satisfy skew-symmetry and the Jacobi identity (`IsLie D`), and let `Voa D` be its vertex superalgebra.
`voaVacExp` is the vacuum expectation value: the only linear functional on `Voa D` that is one on the vacuum and
vanishes on the image of the creation modes of all generators (`voaVacExp_unique`). It vanishes on derivatives
(`voaVacExp_T`), on odd vectors (`voaVacExp_odd`), and on the images of the zero modes of the generators, for example of
currents, whose simple poles do not contain the vacuum (`voaVacExp_zero_mode`).

Let `W` be another vertex superalgebra. The map `prSnd : Voa D ⊗ W → W`, `v ⊗ w ↦ ⟨v⟩ w`, where `⟨v⟩` is the vacuum
expectation value of `v`, is a projection to the second tensor factor. It is not a homomorphism, but it commutes with
the modes of `W` (`prSnd_prod_inr`), preserves the parity (`prSnd_proj`), and vanishes on the images of the creation
modes and of the zero modes of the generators of `D`, with the same assumption on the simple poles (`prSnd_gen`,
`prSnd_zero_mode`).

The functional exists because `Voa D` has a basis of ordered words. The base ring is a commutative `ℚ`-algebra.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} (h : IsLie D)

/-- **The vacuum expectation value** on `Voa D`: the linear functional that is one on the vacuum and vanishes on the
image of the creation modes of all generators. -/
def voaVacExp : D.Voa →ₗ[R] R := h.exists_counit.choose

/-- The vacuum expectation value of the vacuum is one. -/
theorem voaVacExp_vac : voaVacExp h (vac (𝕜 := R)) = 1 := h.exists_counit.choose_spec.1

/-- The vacuum expectation value vanishes on the image of the creation operators. -/
theorem voaVacExp_op (a : G) {m : ℤ} (hm : m < 0) (v : D.Voa) : voaVacExp h (Voa.op D a m v) = 0 :=
  h.exists_counit.choose_spec.2 a m v hm

/-- The vacuum expectation value vanishes on the image of the creation modes of the generators. -/
theorem voaVacExp_gen (a : G) (r : ℕ) (v : D.Voa) :
    voaVacExp h (prod (𝕜 := R) (-1 - (r : ℤ)) (Voa.gen D a) v) = 0 := by
  rw [Voa.prod_gen]; exact voaVacExp_op h a (by omega) v

/-- The vacuum expectation value is the only functional with these two properties. -/
theorem voaVacExp_unique {ε : D.Voa →ₗ[R] R} (h1 : ε (vac (𝕜 := R)) = 1)
    (h2 : ∀ (a : G) (r : ℕ) (v : D.Voa), ε (prod (𝕜 := R) (-1 - (r : ℤ)) (Voa.gen D a) v) = 0) : ε = voaVacExp h :=
  LinearMap.ext <| Voa.linearMap_ext (h1.trans (voaVacExp_vac h).symm) fun a m v hm _ => by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -1 - (r : ℤ) := ⟨(-1 - m).toNat, by omega⟩
    rw [← Voa.prod_gen, h2, voaVacExp_gen]

/-- **Invariance.** If no simple pole of the generator `a` contains the vacuum, then the vacuum expectation value
vanishes on the image of the zero mode of `a`. -/
theorem voaVacExp_zero_mode {a : G} (ha : ∀ c, D.simple a c = 0) (v : D.Voa) :
    voaVacExp h (prod (𝕜 := R) 0 (Voa.gen D a) v) = 0 := by
  rw [Voa.prod_gen]
  refine Voa.linearMap_ext (f := voaVacExp h ∘ₗ Voa.op D a 0) (g := 0) ?_ (fun c m v hm _ => ?_) v
  · change voaVacExp h (Voa.op D a 0 (Voa.vac D)) = 0
    rw [Voa.op_vac D a le_rfl, map_zero]
  · change voaVacExp h (Voa.op D a 0 (Voa.op D c m v)) = 0
    have h1 : ∀ e : G, voaVacExp h (Voa.op D e (0 + m) v) = 0 := fun e => voaVacExp_op h e (by omega) v
    have h2 : D.const a c 0 m = 0 := by
      rw [const, ite_eq_right (by omega : ¬ 0 + m = 0), ha, ite_self, add_zero]
    rw [Voa.op_op, map_add, map_add, map_smul, voaVacExp_op h c hm, LinearOPE.map_linComb, LinearOPE.linComb_eq_zero h1,
      h2, zero_smul, map_zero, smul_zero, add_zero, add_zero]

/-- The vacuum expectation value of a derivative is zero. -/
theorem voaVacExp_T (v : D.Voa) : voaVacExp h (T (𝕜 := R) v) = 0 :=
  Voa.linearMap_ext (f := voaVacExp h ∘ₗ T (𝕜 := R)) (g := 0)
    ((congrArg (voaVacExp h) (T_vac (𝕜 := R))).trans (map_zero (voaVacExp h)))
    (fun a m v hm _ => by
      change voaVacExp h (Voa.transl D (Voa.op D a m v)) = 0
      rw [← sub_add_cancel (Voa.transl D (Voa.op D a m v)) (Voa.op D a m (Voa.transl D v)), Voa.transl_op, map_add,
        map_smul, voaVacExp_op h a (by omega), voaVacExp_op h a hm, smul_zero, add_zero]) v

/-- The vacuum expectation value of an odd vector is zero. -/
theorem voaVacExp_odd (v : D.Voa) : voaVacExp h (proj (𝕜 := R) Parity.odd v) = 0 := by
  -- the parity involution preserves the vacuum and the images of the creation modes
  have h1 : voaVacExp h (Voa.parInv D v) = voaVacExp h v :=
    Voa.linearMap_ext (f := voaVacExp h ∘ₗ Voa.parInv D) (g := voaVacExp h) (congrArg _ (Voa.parInv_vac D))
      (fun a m v hm _ => by
        rw [LinearMap.comp_apply, Voa.parInv_op, map_smul, voaVacExp_op h a hm, voaVacExp_op h a hm, smul_zero]) v
  change voaVacExp h (ratHalf R • (v + sgn R Parity.odd • Voa.parInv D v)) = 0
  rw [map_smul, map_add, map_smul, h1, sgn_odd, neg_one_smul, add_neg_cancel, smul_zero]

instance : IsEvenFunctional (voaVacExp h) := ⟨voaVacExp_odd h⟩

/-- The vacuum expectation value of a vector is the one of its even part. -/
theorem voaVacExp_even (v : D.Voa) : voaVacExp h (proj (𝕜 := R) Parity.even v) = voaVacExp h v := by
  conv_rhs => rw [← proj_add (𝕜 := R) v, map_add, voaVacExp_odd, add_zero]

/-! ### The projection to the second tensor factor -/

section Projection

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- **The projection to the second tensor factor**, `v ⊗ w ↦ ⟨v⟩ w`, where `⟨v⟩` is the vacuum expectation value. -/
def prSnd : D.Voa ⊗[R] W →ₗ[R] W := evalFst (voaVacExp h)

/-- The value of the projection on `v ⊗ w`. -/
theorem prSnd_tmul (v : D.Voa) (w : W) : prSnd h (v ⊗ₜ w) = voaVacExp h v • w := rfl

/-- The projection maps `1 ⊗ w` to `w`. -/
theorem prSnd_inr (w : W) : prSnd h (vac (𝕜 := R) ⊗ₜ w) = w := by rw [prSnd_tmul, voaVacExp_vac, one_smul]

variable [VertexSuperAlgebra R W]

/-- The projection vanishes on the images of the creation modes of the generators of the first factor. -/
theorem prSnd_gen (a : G) {m : ℤ} (hm : m < 0) (t : D.Voa ⊗[R] W) :
    prSnd h (prod (𝕜 := R) m (Voa.gen D a ⊗ₜ vac (𝕜 := R)) t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, prSnd_tmul, Voa.prod_gen, voaVacExp_op h a hm, zero_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- If no simple pole of the generator `a` contains the vacuum, then the projection vanishes on the image of the zero
mode of `a ⊗ 1`. -/
theorem prSnd_zero_mode {a : G} (ha : ∀ c, D.simple a c = 0) (t : D.Voa ⊗[R] W) :
    prSnd h (prod (𝕜 := R) 0 (Voa.gen D a ⊗ₜ vac (𝕜 := R)) t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, prSnd_tmul, voaVacExp_zero_mode h ha, zero_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- **The projection commutes with the modes of the second factor.** -/
theorem prSnd_prod_inr (w : W) (m : ℤ) (t : D.Voa ⊗[R] W) :
    prSnd h (prod (𝕜 := R) m (vac (𝕜 := R) ⊗ₜ w) t) = prod (𝕜 := R) m w (prSnd h t) := by
  -- for homogeneous vectors, the sign occurs only if the vacuum expectation value vanishes
  have key : ∀ (r r' : Parity) (v : D.Voa) (u : W), prSnd h (prod (𝕜 := R) m
      (vac (𝕜 := R) ⊗ₜ proj (𝕜 := R) r w) (proj (𝕜 := R) r' v ⊗ₜ u)) =
        prod (𝕜 := R) m (proj (𝕜 := R) r w) (prSnd h (proj (𝕜 := R) r' v ⊗ₜ[R] u)) := by
    intro r r' v u
    rw [VertexAlgebraTools.tensor_prod_vac_left_homog_tmul m (proj_self r w) (proj_self r' v), map_smul, prSnd_tmul,
      prSnd_tmul, map_smul]
    cases r' with
    | even => rw [Parity.koszulSign_even_right, one_smul]
    | odd => rw [voaVacExp_odd, zero_smul, smul_zero]
  induction t using TensorProduct.inductionOn with
  | tmul v u =>
    rw [← proj_add (𝕜 := R) v, ← proj_add (𝕜 := R) w]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.add_apply, key]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The projection preserves the parity. -/
theorem prSnd_proj (r : Parity) (t : D.Voa ⊗[R] W) :
    prSnd h (proj (𝕜 := R) r t) = proj (𝕜 := R) r (prSnd h t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w =>
    cases r with
    | even =>
      change prSnd h (tensorProj Parity.even (v ⊗ₜ[R] w)) = _
      rw [tensorProj_even_tmul, map_add, prSnd_tmul, prSnd_tmul, prSnd_tmul, voaVacExp_odd, voaVacExp_even, zero_smul,
        add_zero, map_smul]
    | odd =>
      change prSnd h (tensorProj Parity.odd (v ⊗ₜ[R] w)) = _
      rw [tensorProj_odd_tmul, map_add, prSnd_tmul, prSnd_tmul, prSnd_tmul, voaVacExp_odd, voaVacExp_even, zero_smul,
        add_zero, map_smul]

end Projection

end VertexAlgebraTools
