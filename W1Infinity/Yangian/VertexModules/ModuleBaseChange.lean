module

public import VertexAlgebraTools.Modules.Pullback
public import W1Infinity.Yangian.Modes.FullyFaithful
public import W1Infinity.Yangian.Level.Specialization

/-!
# Semilinear intertwiners of W modules and the affine Yangian

Let `g : R →+* S` carry the three W parameters to the parameters of a second algebra.
A `g`-semilinear map of modules intertwines the vertex operators precisely when it
intertwines the Yangian actions along `AffineYangian.specialize`.

Pull back the target module to `R`. Its current, stress tensor and spin-three modes
are the original operators. In particular the locally finite sum in the Hamiltonian
acts by the same formula, term by term. Checking `e₀, f₀, ψ₃` then identifies the two
Yangian actions. This reduces the converse to the fixed-ring theorem `isHom_iff_yangian`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexModule Yangian.AffineYangian

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  (g : R →+* S) (ε₁ ε₂ ψ : R)
  {M N : Type*} [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
  [AddCommGroup N] [Module S N] [VertexModule S (W1Inf S (g ε₁) (g ε₂) (g ψ)) N]

local notation "φ" => map (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) g rfl rfl rfl
local notation "hφ" => map_isVertexHom (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) g rfl rfl rfl
local notation "sp" => specialize g (map_sigma₂ g ε₁ ε₂) (map_sigma₃ g ε₁ ε₂)

section Pullback

/-- Restricting the target action along the W specialization preserves the current modes. -/
theorem pullback_modeJ (n : ℤ) (v : N) :
    letI := Module.compHom N g
    letI := pullback N hφ
    modeJ ε₁ ε₂ ψ N n v = modeJ (g ε₁) (g ε₂) (g ψ) N n v := by
  dsimp only [modeJ, J]
  rw [pullback_act, map_gen]

/-- The Virasoro modes agree on the pulled-back module. -/
theorem pullback_modeL (n : ℤ) (v : N) :
    letI := Module.compHom N g
    letI := pullback N hφ
    modeL ε₁ ε₂ ψ N n v = modeL (g ε₁) (g ε₂) (g ψ) N n v := by
  dsimp only [modeL]
  rw [pullback_act, map_stress]

/-- The spin-three modes agree on the pulled-back module. -/
theorem pullback_modeV (n : ℤ) (v : N) :
    letI := Module.compHom N g
    letI := pullback N hφ
    modeV ε₁ ε₂ ψ N n v = modeV (g ε₁) (g ε₂) (g ψ) N n v := by
  dsimp only [modeV]
  rw [pullback_act, map_spin3]

/-- The Hamiltonian pulls back without any hypothesis on the level or the kernel of `g`. -/
theorem pullback_yangianT (v : N) :
    letI := Module.compHom N g
    letI := pullback N hφ
    yangianT ε₁ ε₂ ψ N v = yangianT (g ε₁) (g ε₂) (g ψ) N v := by
  let := Module.compHom N g
  have hs (r : R) (w : N) : r • w = g r • w := rfl
  simp only [yangianT, Yangian.hamiltonian, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Yangian.bilocal, VertexAlgebraTools.locSum_apply, mul_apply_eq_comp, hs, map_ratHalf,
    map_mul, map_ratInv, map_sigma₃, map_add, map_natCast, map_one, pullback_modeJ, pullback_modeL,
    pullback_modeV]

/-- The Yangian action obtained by pulling back the vertex module coincides with
restriction along the specialization of the presented affine Yangian. -/
theorem pullback_yangianAction (a : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (v : N) :
    letI := Module.compHom N g
    letI := pullback N hφ
    yangianAction ε₁ ε₂ ψ N a v = yangianAction (g ε₁) (g ε₂) (g ψ) N (sp a) v := by
  let := Module.compHom N g
  have hs (r : R) (w : N) : r • w = g r • w := rfl
  have ha : a ∈ (⊤ : Subalgebra R (Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂))) := Algebra.mem_top
  rw [← Yangian.AffineYangian.adjoin_eq_top] at ha
  induction ha using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    obtain rfl | rfl | rfl := hx
    · rw [specialize_e, yangianAction_e, yangianAction_e]
      exact pullback_modeJ g ε₁ ε₂ ψ (-1) v
    · rw [specialize_f, yangianAction_f, yangianAction_f]
      exact congrArg Neg.neg (pullback_modeJ g ε₁ ε₂ ψ 1 v)
    · rw [specialize_psi, yangianAction_psi, yangianAction_psi, yangianPsi_three, yangianPsi_three]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, hs, map_mul, map_sigma₃, map_ofNat,
        pullback_yangianT, pullback_modeL]
  | algebraMap r => rw [specialize_scalar, AlgHom.commutes, AlgHom.commutes]; rfl
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul x y _ _ hx hy => simp only [map_mul, mul_apply_eq_comp, hx, hy]

end Pullback

variable (F : M →ₛₗ[g] N)

/-- **Semilinear full faithfulness.** An intertwiner of W modules over `g` is exactly an
intertwiner of Yangian modules over the induced map of affine Yangians. -/
theorem isHomOver_iff_yangian :
    IsHomOver φ F ↔ ∀ a v, F (yangianAction ε₁ ε₂ ψ M a v) =
      yangianAction (g ε₁) (g ε₂) (g ψ) N (sp a) (F v) := by
  let := Module.compHom N g
  let := pullback N hφ
  rw [isHomOver_iff hφ, isHom_iff_yangian]
  simp only [pullback_yangianAction]
  rfl

/-- A semilinear intertwiner commutes with the Hamiltonian. -/
theorem map_yangianT_of_isHomOver (hF : IsHomOver φ F) (v : M) :
    F (yangianT ε₁ ε₂ ψ M v) = yangianT (g ε₁) (g ε₂) (g ψ) N (F v) := by
  let := Module.compHom N g
  let := pullback N hφ
  exact (FullyFaithful.map_yangianT ((isHomOver_iff hφ).mp hF) v).trans
    (pullback_yangianT g ε₁ ε₂ ψ (F v))

/-- A semilinear intertwiner commutes with every current mode. -/
theorem map_modeJ_of_isHomOver (hF : IsHomOver φ F) (n : ℤ) (v : M) :
    F (modeJ ε₁ ε₂ ψ M n v) = modeJ (g ε₁) (g ε₂) (g ψ) N n (F v) := by
  unfold modeJ J
  rw [hF, map_gen]

/-- All raising modes commute with an intertwiner over the coefficient map. -/
theorem map_yangianE_of_isHomOver (hF : IsHomOver φ F) (j : ℕ) (v : M) :
    F (yangianE ε₁ ε₂ ψ M j v) = yangianE (g ε₁) (g ε₂) (g ψ) N j (F v) := by
  simpa only [specialize_e, yangianAction_e] using
    (isHomOver_iff_yangian g ε₁ ε₂ ψ F).mp hF (e _ _ j) v

/-- All lowering modes commute with an intertwiner over the coefficient map. -/
theorem map_yangianF_of_isHomOver (hF : IsHomOver φ F) (j : ℕ) (v : M) :
    F (yangianF ε₁ ε₂ ψ M j v) = yangianF (g ε₁) (g ε₂) (g ψ) N j (F v) := by
  simpa only [specialize_f, yangianAction_f] using
    (isHomOver_iff_yangian g ε₁ ε₂ ψ F).mp hF (f _ _ j) v

/-- The canonical specialization on the PBW module intertwines the adjoint Yangian actions. -/
theorem map_yangianActionAdjoint (a : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂))
    (v : W1Inf R ε₁ ε₂ ψ) :
    φ (yangianActionAdjoint ε₁ ε₂ ψ a v) =
      yangianActionAdjoint (g ε₁) (g ε₂) (g ψ) (sp a) (φ v) := by
  let := adjoint R (W1Inf R ε₁ ε₂ ψ)
  let := adjoint S (W1Inf S (g ε₁) (g ε₂) (g ψ))
  exact (isHomOver_iff_yangian g ε₁ ε₂ ψ φ).mp (hφ).map_prod a v

/-- The same identity with prescribed target parameters, for example when a polynomial
level is evaluated at zero. The parameter equalities determine both Yangian parameters. -/
theorem map_yangianActionAdjoint_of_eq {a b χ : S} (ha : g ε₁ = a) (hb : g ε₂ = b) (hχ : g ψ = χ)
    (x : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (v : W1Inf R ε₁ ε₂ ψ) :
    map g ha hb hχ (yangianActionAdjoint ε₁ ε₂ ψ x v) =
      yangianActionAdjoint a b χ (specialize g (by rw [map_sigma₂, ha, hb])
        (by rw [map_sigma₃, ha, hb]) x) (map g ha hb hχ v) := by
  subst a b χ
  exact map_yangianActionAdjoint g ε₁ ε₂ ψ x v

end W1Infinity.W1Inf
