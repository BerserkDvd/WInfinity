module

public import W1Infinity.Foundation.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homomorphisms, vertex subalgebras and commutants
-/

@[expose] public section

noncomputable section

open scoped Polynomial
open W1Infinity.Algebra

namespace W1Infinity.VOA

section MorphismsAndSubalgebras

variable (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- A homomorphism of vertex (super)algebras over `𝕜`. -/
structure VertexAlgHom (V W : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] extends V →ₗ[𝕜] W where
  map_proj' : ∀ (p : Parity) (a : V), toLinearMap (VertexSuperAlgebra.proj (𝕜 := 𝕜) p a) =
    VertexSuperAlgebra.proj (𝕜 := 𝕜) p (toLinearMap a)
  map_vac' : toLinearMap (VertexSuperAlgebra.vac (𝕜 := 𝕜)) = VertexSuperAlgebra.vac (𝕜 := 𝕜)
  map_T' : ∀ a : V, toLinearMap (VertexSuperAlgebra.T (𝕜 := 𝕜) a) =
    VertexSuperAlgebra.T (𝕜 := 𝕜) (toLinearMap a)
  map_prod' : ∀ (n : ℤ) (a b : V),
    toLinearMap (VertexSuperAlgebra.prod (𝕜 := 𝕜) n a b) =
      VertexSuperAlgebra.prod (𝕜 := 𝕜) n (toLinearMap a) (toLinearMap b)

namespace VertexAlgHom

variable {𝕜} {U V W : Type*}
  [AddCommGroup U] [Module 𝕜 U] [VertexSuperAlgebra 𝕜 U]
  [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]

instance : FunLike (VertexAlgHom 𝕜 V W) V W where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (VertexAlgHom 𝕜 V W) 𝕜 V W where
  map_add f := f.toLinearMap.map_add'
  map_smulₛₗ f := f.toLinearMap.map_smul'

@[ext]
theorem ext {f g : VertexAlgHom 𝕜 V W} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem map_proj (f : VertexAlgHom 𝕜 V W) (p : Parity) (a : V) :
    f (VertexSuperAlgebra.proj (𝕜 := 𝕜) p a) = VertexSuperAlgebra.proj (𝕜 := 𝕜) p (f a) :=
  f.map_proj' p a

@[simp] theorem map_vac (f : VertexAlgHom 𝕜 V W) :
    f (VertexSuperAlgebra.vac (𝕜 := 𝕜)) = VertexSuperAlgebra.vac (𝕜 := 𝕜) :=
  f.map_vac'

@[simp] theorem map_T (f : VertexAlgHom 𝕜 V W) (a : V) :
    f (VertexSuperAlgebra.T (𝕜 := 𝕜) a) = VertexSuperAlgebra.T (𝕜 := 𝕜) (f a) :=
  f.map_T' a

@[simp] theorem map_prod (f : VertexAlgHom 𝕜 V W) (n : ℤ) (a b : V) :
    f (VertexSuperAlgebra.prod (𝕜 := 𝕜) n a b) =
      VertexSuperAlgebra.prod (𝕜 := 𝕜) n (f a) (f b) :=
  f.map_prod' n a b

/-- Identity vertex algebra homomorphism. -/
def id (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] :
    VertexAlgHom 𝕜 V V where
  toLinearMap := LinearMap.id
  map_proj' _ _ := rfl
  map_vac' := rfl
  map_T' _ := rfl
  map_prod' _ _ _ := rfl

/-- Composition of vertex algebra homomorphisms. -/
def comp (g : VertexAlgHom 𝕜 V W) (f : VertexAlgHom 𝕜 U V) : VertexAlgHom 𝕜 U W where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_proj' p a := by change g (f _) = _; rw [f.map_proj, g.map_proj]; rfl
  map_vac' := by change g (f _) = _; rw [f.map_vac, g.map_vac]
  map_T' a := by change g (f _) = _; rw [f.map_T, g.map_T]; rfl
  map_prod' n a b := by change g (f _) = _; rw [f.map_prod, g.map_prod]; rfl

end VertexAlgHom

/-- A $\mathbb{Z}/2$-graded **Vertex Subalgebra** of a vertex (super)algebra `V`. -/
structure VertexSubalgebra (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] where
  carrier : Submodule 𝕜 V
  proj_mem' : ∀ (p : Parity) {a : V}, a ∈ carrier → VertexSuperAlgebra.proj (𝕜 := 𝕜) p a ∈ carrier
  vac_mem' : VertexSuperAlgebra.vac (𝕜 := 𝕜) ∈ carrier
  T_mem' : ∀ {a : V}, a ∈ carrier → VertexSuperAlgebra.T (𝕜 := 𝕜) a ∈ carrier
  prod_mem' : ∀ (n : ℤ) {a b : V}, a ∈ carrier → b ∈ carrier →
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n a b ∈ carrier

namespace VertexSubalgebra

variable {𝕜} {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

instance : SetLike (VertexSubalgebra 𝕜 V) V where
  coe S := S.carrier
  coe_injective S T h := by
    cases S; cases T; congr; exact SetLike.coe_injective h

/-- Inherited `VertexSuperAlgebra` structure on any `VertexSubalgebra 𝕜 V`. -/
instance instVertexSuperAlgebra (S : VertexSubalgebra 𝕜 V) : VertexSuperAlgebra 𝕜 S.carrier where
  proj p :=
    { toFun := fun x => ⟨VertexSuperAlgebra.proj (𝕜 := 𝕜) p x.val, S.proj_mem' p x.property⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add _ x.val y.val
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul _ c x.val }
  proj_add x := by apply Subtype.ext; exact VertexSuperAlgebra.proj_add x.val
  proj_comp p q x := by
    apply Subtype.ext
    change VertexSuperAlgebra.proj (𝕜 := 𝕜) p (VertexSuperAlgebra.proj (𝕜 := 𝕜) q x.val) = _
    rw [VertexSuperAlgebra.proj_comp]
    split_ifs <;> rfl
  vac := ⟨VertexSuperAlgebra.vac (𝕜 := 𝕜), S.vac_mem'⟩
  proj_vac := by apply Subtype.ext; exact VertexSuperAlgebra.proj_vac
  T :=
    { toFun := fun x => ⟨VertexSuperAlgebra.T (𝕜 := 𝕜) x.val, S.T_mem' x.property⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add _ x.val y.val
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul _ c x.val }
  proj_T p x := by apply Subtype.ext; exact VertexSuperAlgebra.proj_T p x.val
  T_vac := by apply Subtype.ext; exact VertexSuperAlgebra.T_vac
  prod n :=
    { toFun := fun x =>
        { toFun := fun y =>
            ⟨VertexSuperAlgebra.prod (𝕜 := 𝕜) n x.val y.val, S.prod_mem' n x.property y.property⟩
          map_add' := fun y z => by apply Subtype.ext; exact map_add _ y.val z.val
          map_smul' := fun c y => by apply Subtype.ext; exact map_smul _ c y.val }
      map_add' := fun x y => by
        ext z; exact LinearMap.congr_fun (map_add (VertexSuperAlgebra.prod (𝕜 := 𝕜) n) x.val y.val) z.val
      map_smul' := fun c x => by
        ext z; exact LinearMap.congr_fun (map_smul (VertexSuperAlgebra.prod (𝕜 := 𝕜) n) c x.val) z.val }
  proj_prod n p q x y := by apply Subtype.ext; exact VertexSuperAlgebra.proj_prod n p q x.val y.val
  truncation x y := by
    obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) x.val y.val
    exact ⟨N, fun n hn => by apply Subtype.ext; exact hN n hn⟩
  vac_neg_one y := by apply Subtype.ext; exact VertexSuperAlgebra.vac_neg_one y.val
  vac_prod_ne n y hn := by apply Subtype.ext; exact VertexSuperAlgebra.vac_prod_ne n y.val hn
  prod_vac_neg_one x := by apply Subtype.ext; exact VertexSuperAlgebra.prod_vac_neg_one x.val
  prod_vac_nonneg n x hn := by apply Subtype.ext; exact VertexSuperAlgebra.prod_vac_nonneg n x.val hn
  prod_T_left n x y := by apply Subtype.ext; exact VertexSuperAlgebra.prod_T_left n x.val y.val
  T_prod n x y := by apply Subtype.ext; exact VertexSuperAlgebra.T_prod n x.val y.val
  borcherds {p q a b} c m n k ha hb := by
    apply Subtype.ext
    have ha' : VertexSuperAlgebra.proj (𝕜 := 𝕜) p a.val = a.val := congrArg Subtype.val ha
    have hb' : VertexSuperAlgebra.proj (𝕜 := 𝕜) q b.val = b.val := congrArg Subtype.val hb
    have hLsupp : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        genChoose (m : 𝕜) j •
          (⟨VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + n - j)
            (VertexSuperAlgebra.prod (𝕜 := 𝕜) (k + j) a.val b.val) c.val,
            S.prod_mem' _ (S.prod_mem' _ a.property b.property) c.property⟩ : S.carrier) = 0 := by
      obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) a.val b.val
      refine ⟨Int.toNat (max ((N : ℤ) - k) 0), fun j hj => ?_⟩
      apply Subtype.ext
      change genChoose (m : 𝕜) j •
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + n - j)
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (k + j) a.val b.val) c.val = 0
      rw [hN (k + j) (by omega), map_zero, LinearMap.zero_apply, smul_zero]
    have hRsupp : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
          ((⟨VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + k - j) a.val
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) b.val c.val),
              S.prod_mem' _ a.property (S.prod_mem' _ b.property c.property)⟩ : S.carrier) -
            (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) •
              (⟨VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + k - j) b.val
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + j) a.val c.val),
                S.prod_mem' _ b.property (S.prod_mem' _ a.property c.property)⟩ : S.carrier)) = 0 := by
      obtain ⟨N₁, hN₁⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) b.val c.val
      obtain ⟨N₂, hN₂⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) a.val c.val
      refine ⟨max (Int.toNat (max ((N₁ : ℤ) - n) 0)) (Int.toNat (max ((N₂ : ℤ) - m) 0)), fun j hj => ?_⟩
      apply Subtype.ext
      change ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + k - j) a.val
            (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) b.val c.val) -
          (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) •
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + k - j) b.val
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + j) a.val c.val)) = 0
      rw [hN₁ (n + j) (by omega), hN₂ (m + j) (by omega), map_zero, map_zero, smul_zero,
        sub_self, smul_zero]
    have hvalL := map_finiteSum S.carrier.subtype hLsupp
    have hvalR := map_finiteSum S.carrier.subtype hRsupp
    change S.carrier.subtype _ = S.carrier.subtype _
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hvalL, hvalR]
    exact VertexSuperAlgebra.borcherds (𝕜 := 𝕜) c.val m n k ha' hb'

/-- Canonical inclusion `S → V` as a `VertexAlgHom`. -/
def valHom (S : VertexSubalgebra 𝕜 V) : VertexAlgHom 𝕜 S.carrier V where
  toLinearMap := S.carrier.subtype
  map_proj' _ _ := rfl
  map_vac' := rfl
  map_T' _ := rfl
  map_prod' _ _ _ := rfl

end VertexSubalgebra

/-! ### The commutant is a vertex subalgebra -/

/-- The **Commutant (Coset)**
$\mathrm{Com}(W, V) := \{a \in V \mid \forall w \in W, \forall n \in \mathbb{N},\; w_{(n)} a = 0\}$
of a subset `W ⊆ V` inside a vertex superalgebra `V`. -/
def commutantSubmodule {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (W : Set V) : Submodule 𝕜 V where
  carrier := { a : V | ∀ w ∈ W, ∀ n : ℕ, VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) w a = 0 }
  add_mem' {a b} ha hb w hw n := by
    rw [map_add, ha w hw n, hb w hw n, add_zero]
  zero_mem' w _ n := map_zero _
  smul_mem' c {a} ha w hw n := by
    rw [map_smul, ha w hw n, smul_zero]

/-- **Theorem `commutant_is_subva`**:
For any $\mathbb{Z}/2$-graded subset `W ⊆ V` (i.e. closed under `proj even` and `proj odd`),
the commutant $\mathrm{Com}(W, V)$ is a `VertexSubalgebra 𝕜 V`. -/
def commutant_is_subva {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (W : Set V) (hW : ∀ p : Parity, ∀ w ∈ W, VertexSuperAlgebra.proj (𝕜 := 𝕜) p w ∈ W) :
    VertexSubalgebra 𝕜 V where
  carrier := commutantSubmodule 𝕜 W
  proj_mem' p {a} ha w hw n := by
    -- Decompose `w = w_0 + w_1` into homogeneous parts (which remain in `W`).
    have hw_split : w = VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even w +
        VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd w :=
      (VertexSuperAlgebra.proj_add w).symm
    have hhom : ∀ q : Parity,
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w)
          (VertexSuperAlgebra.proj (𝕜 := 𝕜) p a) = 0 := by
      intro q
      have h0 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ)
          (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w) a = 0 := ha _ (hW q w hw) n
      have ha_split : a = VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a +
          VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a := (VertexSuperAlgebra.proj_add a).symm
      have hkill : ∀ p' : Parity, p' ≠ p →
          VertexSuperAlgebra.proj (𝕜 := 𝕜) (q + p)
            (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w)
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) p' a)) = 0 := by
        intro p' hne
        rw [← VertexSuperAlgebra.proj_prod (𝕜 := 𝕜) (n : ℤ) q p' w a,
          VertexSuperAlgebra.proj_ne (q + p) (q + p')]
        cases q <;> cases p <;> cases p' <;> first | exact absurd rfl hne | decide
      cases p with
      | even =>
        have h1 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w) a =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w)
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a) +
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w)
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a) := by
          conv_lhs => rw [ha_split]
          rw [map_add]
        have h2 := congrArg (VertexSuperAlgebra.proj (𝕜 := 𝕜) (q + Parity.even)) h1
        rw [h0, map_zero, map_add, VertexSuperAlgebra.proj_prod, hkill Parity.odd (by decide),
          add_zero] at h2
        exact h2.symm
      | odd =>
        have h1 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w) a =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w)
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a) +
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w)
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a) := by
          conv_lhs => rw [ha_split]
          rw [map_add]
        have h2 := congrArg (VertexSuperAlgebra.proj (𝕜 := 𝕜) (q + Parity.odd)) h1
        rw [h0, map_zero, map_add, VertexSuperAlgebra.proj_prod, hkill Parity.even (by decide),
          zero_add] at h2
        exact h2.symm
    conv_lhs => rw [hw_split]
    rw [map_add, LinearMap.add_apply, hhom Parity.even, hhom Parity.odd, add_zero]
  vac_mem' w _ n := VertexSuperAlgebra.prod_vac_nonneg (n : ℤ) w (Int.natCast_nonneg n)
  T_mem' {a} ha w hw n := by
    have hT := VertexSuperAlgebra.T_prod (𝕜 := 𝕜) (n : ℤ) w a
    rw [ha w hw n, map_zero, VertexSuperAlgebra.prod_T_left] at hT
    cases n with
    | zero =>
      simp only [Nat.cast_zero, Int.cast_zero, neg_zero, zero_smul, zero_add] at hT
      exact hT.symm
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hk, ha w hw k, smul_zero, zero_add] at hT
      exact hT.symm
  prod_mem' m {a b} ha hb w hw n := by
    -- Use Borcherds commutator on homogeneous components of `w` and `a`.
    have hw_split : w = VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even w +
        VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd w := (VertexSuperAlgebra.proj_add w).symm
    have ha_split : a = VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a +
        VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a := (VertexSuperAlgebra.proj_add a).symm
    have ha_proj : ∀ p : Parity, VertexSuperAlgebra.proj (𝕜 := 𝕜) p a ∈ commutantSubmodule 𝕜 W := by
      intro p w' hw' k
      have h0 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (k : ℤ) w' a = 0 := ha w' hw' k
      have hw'_split : w' = VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even w' +
          VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd w' := (VertexSuperAlgebra.proj_add w').symm
      have hhom : ∀ q : Parity,
          VertexSuperAlgebra.prod (𝕜 := 𝕜) (k : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w')
            (VertexSuperAlgebra.proj (𝕜 := 𝕜) p a) = 0 := by
        intro q
        have h0q : VertexSuperAlgebra.prod (𝕜 := 𝕜) (k : ℤ)
            (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w') a = 0 := ha _ (hW q w' hw') k
        have h1 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (k : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w') a =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (k : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w')
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a) +
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (k : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w')
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a) := by
          conv_lhs => rw [ha_split]
          rw [map_add]
        have h2 := congrArg (VertexSuperAlgebra.proj (𝕜 := 𝕜) (q + p)) h1
        rw [h0q, map_zero, map_add] at h2
        cases p with
        | even =>
          rw [VertexSuperAlgebra.proj_prod] at h2
          have hkill : VertexSuperAlgebra.proj (𝕜 := 𝕜) (q + Parity.even)
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (k : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w')
                (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a)) = 0 := by
            rw [← VertexSuperAlgebra.proj_prod (𝕜 := 𝕜) (k : ℤ) q Parity.odd w' a,
              VertexSuperAlgebra.proj_ne (q + Parity.even) (q + Parity.odd)]
            cases q <;> decide
          rw [hkill, add_zero] at h2; exact h2.symm
        | odd =>
          rw [VertexSuperAlgebra.proj_prod] at h2
          have hkill : VertexSuperAlgebra.proj (𝕜 := 𝕜) (q + Parity.odd)
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (k : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) q w')
                (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a)) = 0 := by
            rw [← VertexSuperAlgebra.proj_prod (𝕜 := 𝕜) (k : ℤ) q Parity.even w' a,
              VertexSuperAlgebra.proj_ne (q + Parity.odd) (q + Parity.even)]
            cases q <;> decide
          rw [hkill, zero_add] at h2; exact h2.symm
      conv_lhs => rw [hw'_split]
      rw [map_add, LinearMap.add_apply, hhom Parity.even, hhom Parity.odd, add_zero]
    have hcomm_hom : ∀ (p q : Parity),
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (VertexSuperAlgebra.proj (𝕜 := 𝕜) p w)
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) m (VertexSuperAlgebra.proj (𝕜 := 𝕜) q a) b) = 0 := by
      intro p q
      have hc := VertexSuperAlgebra.borcherds_comm (𝕜 := 𝕜) b (n : ℤ) m
        (VertexSuperAlgebra.proj_self p w) (VertexSuperAlgebra.proj_self q a)
      rw [hb _ (hW p w hw) n, map_zero, smul_zero, sub_zero] at hc
      rw [hc]
      apply finiteSum_eq_zero
      intro j
      rw [ha_proj q _ (hW p w hw) j, map_zero, LinearMap.zero_apply, smul_zero]
    conv_lhs => rw [hw_split, ha_split]
    simp only [map_add, LinearMap.add_apply, hcomm_hom, add_zero]

/-- Specialization of `commutant_is_subva` to a `VertexSubalgebra 𝕜 V`. -/
def commutantOfSubalgebra {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (W : VertexSubalgebra 𝕜 V) : VertexSubalgebra 𝕜 V :=
  commutant_is_subva 𝕜 (W.carrier : Set V) (fun p _ hw => W.proj_mem' p hw)

end MorphismsAndSubalgebras

end W1Infinity.VOA
