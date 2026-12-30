module

public import VertexAlgebraTools.OperatorProducts.ConformalWeights
public import VertexAlgebraTools.Representations.SymmetricAlgebra
public import VertexAlgebraTools.LeadingTerms.SymbolAlgebra

import VertexAlgebraTools.LeadingTerms.CreationOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The separation of a block of letters

Let `F` be the algebra of the polynomials in the supercommuting variables `a₍ₘ₎`, `m < 0`, for letters `a` with the
parities `par a` (`SymbolAlgebra K par`). Choose a mode `m₀ < 0` and some of the letters. The variables `a₍ₘ₀₎` for
these letters form a block. They are numbered by a finite index set `R`: the function `c` has the value `some r` on the
letter with the number `r`, and the value `none` on the letters that are not chosen. Let `S` be the symmetric algebra
with the variables `e_r`, `r ∈ R` (`Representations.SymmetricAlgebra`). The field has characteristic zero.

* `separation`: **the linear map `Δ : F → S ⊗ F` that separates the letters of the block from the others.** It maps the
  vacuum to `1 ⊗ |0⟩`, the creation operators of the block to the multiplications with the variables `e_r` on `S`, and
  the other creation operators to `u ⊗ f ↦ (-1)^(|a||u|) u ⊗ a₍ₘ₎f` (`separation_vac`, `separation_op`).
* `separation_injective`: this map is injective.
* `separation_derivation`: let `D` be a derivation of `F` that maps the letters of the block to combinations of letters
  of the block, and the other letters to combinations of the other letters. Then `Δ D = (E ⊗ 1 + (-1)^(|D||·|) ⊗ D) Δ`,
  where `E` is the derivation of `S` that is given by the action of `D` on the letters of the block. `separation_energy`
  is the same statement for the operator that multiplies a polynomial of a given weight by its weight.
* `letterSpan D P`: the polynomials in the creation operators that belong to a set `P`. `tensorIn V Q`: the subspace
  `V ⊗ Q` of `V ⊗ F`. By `separation_mem` the second factor of `Δ f` contains only those letters of `f` that do not
  belong to the block.

*Proofs.* The operators on `S ⊗ F` supercommute, so the map exists by the universal property of the polynomials
(`exists_freeLift`). The left inverse maps `u ⊗ f` to the value of the polynomial `u` at the operators of the block,
applied to `f`. The other statements are proved by induction over the letters of a word.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

section Separation

variable {K : Type*} [Field K] [Algebra ℚ K] {G : Type*} {par : G → Parity} {R : Type*} [Fintype R]
  [DecidableEq R] {q : R → Parity}

/-! ### The operators of the letters -/

/-- The variable that belongs to the creation operator `a₍ₘ₎`, if this operator belongs to the block. The block consists
of the operators `a₍ₘ₎` with `m = m₀` for the letters `a` with `c a = some r`. -/
def blockVar (c : G → Option R) (m₀ : ℤ) (a : G) (m : ℤ) : Option R := if m = m₀ then c a else none

omit [Fintype R] [DecidableEq R] in
/-- The operator `a₍ₘ₎` belongs to the block, with the variable `r`, if and only if `m = m₀` and `a` is the letter with
the number `r`. -/
theorem blockVar_eq_some {c : G → Option R} {m₀ : ℤ} {a : G} {m : ℤ} {r : R} :
    blockVar c m₀ a m = some r ↔ m = m₀ ∧ c a = some r := by
  unfold blockVar
  split_ifs with h <;> simp [h]

omit [Fintype R] [DecidableEq R] in
/-- The operator `a₍ₘ₎` does not belong to the block if and only if `m ≠ m₀` or `a` is not one of the chosen letters. -/
theorem blockVar_eq_none {c : G → Option R} {m₀ : ℤ} {a : G} {m : ℤ} :
    blockVar c m₀ a m = none ↔ (m = m₀ → c a = none) := by
  unfold blockVar
  split_ifs with h <;> simp [h]

variable [CharZero K]

variable (K par q) in
/-- **The operators of the letters on the tensor product `S ⊗ F`** of the symmetric algebra `S` with the variables of
the block and of the algebra `F` of all letters. The creation operators of the block act by the multiplication with the
variables of `S`, and the others by `u ⊗ f ↦ (-1)^(|a||u|) u ⊗ a₍ₘ₎f`. -/
def blockOp (c : G → Option R) (m₀ : ℤ) (a : G) (m : ℤ) :
    Module.End K (((Σ b, SymIndex q b) →₀ K) ⊗[K] SymbolAlgebra K par) :=
  (blockVar c m₀ a m).elim (TensorProduct.map ((symAll K q).signOp (par a)) (Voa.op _ a m)) fun r =>
    TensorProduct.map (mulAll K q r) LinearMap.id

variable {c : G → Option R} {m₀ : ℤ}

/-- The creation operators of the block act on `S ⊗ F` by the multiplication with their variables. -/
theorem blockOp_some {a : G} {m : ℤ} {r : R} (h : blockVar c m₀ a m = some r) :
    blockOp K par q c m₀ a m = TensorProduct.map (mulAll K q r) LinearMap.id := by rw [blockOp, h]; rfl

/-- The other creation operators act by `u ⊗ f ↦ (-1)^(|a||u|) u ⊗ a₍ₘ₎f`. -/
theorem blockOp_none {a : G} {m : ℤ} (h : blockVar c m₀ a m = none) :
    blockOp K par q c m₀ a m = TensorProduct.map ((symAll K q).signOp (par a)) (Voa.op _ a m) := by
  rw [blockOp, h]; rfl

/-- The operators of the letters supercommute. -/
private theorem blockOp_comm (hc : ∀ a r, c a = some r → par a = q r) (a a' : G) (m m' : ℤ)
    (z : ((Σ b, SymIndex q b) →₀ K) ⊗[K] SymbolAlgebra K par) :
    blockOp K par q c m₀ a m (blockOp K par q c m₀ a' m' z) =
      Parity.koszulSign K (par a) (par a') • blockOp K par q c m₀ a' m' (blockOp K par q c m₀ a m z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul u f =>
    cases h : blockVar c m₀ a m with
    | none =>
      cases h' : blockVar c m₀ a' m' with
      | none =>
        rw [blockOp_none h, blockOp_none h', TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, signOp_signOp, signOp_signOp, comm_op_op, TensorProduct.tmul_smul, Parity.add_comm]
      | some r =>
        have h1 := hc a' r (blockVar_eq_some.mp h').2
        rw [blockOp_none h, blockOp_some h', TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, symAll_signOp_mulAll, TensorProduct.smul_tmul', h1]
        rfl
    | some r =>
      have h1 := hc a r (blockVar_eq_some.mp h).2
      cases h' : blockVar c m₀ a' m' with
      | none =>
        rw [blockOp_some h, blockOp_none h', TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, symAll_signOp_mulAll, ← TensorProduct.smul_tmul', smul_smul, h1,
          Parity.koszulSign_comm K (par a'), Parity.koszulSign_mul_self, one_smul]
        rfl
      | some r' =>
        have h2 := hc a' r' (blockVar_eq_some.mp h').2
        rw [blockOp_some h, blockOp_some h', TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, mulAll_mulAll, TensorProduct.smul_tmul', h1, h2]

/-! ### The separation of a block -/

/-- **The separation of a block of letters.** Let the letters `a` with `c a = some r` have the parity `q r`. There is a
linear map `Δ : F → S ⊗ F` that maps the vacuum to `1 ⊗ |0⟩`, the creation operators `a₍ₘ₎` of the block to the
multiplications with the variables of `S`, and the other creation operators to `(-1)^(|a||·|) ⊗ a₍ₘ₎`. -/
theorem exists_separation (m₀ : ℤ) (hc : ∀ a r, c a = some r → par a = q r) :
    ∃ Δ : SymbolAlgebra K par →ₗ[K] ((Σ b, SymIndex q b) →₀ K) ⊗[K] SymbolAlgebra K par,
      Δ (Voa.vac _) = Finsupp.single (symOne q) 1 ⊗ₜ Voa.vac _ ∧
        ∀ a m v, m < 0 → Δ (Voa.op _ a m v) = blockOp K par q c m₀ a m (Δ v) :=
  exists_freeLift (R := K) (par := par) (M := ((Σ b, SymIndex q b) →₀ K) ⊗[K] SymbolAlgebra K par)
    (blockOp K par q c m₀) (fun a a' m m' _ _ => blockOp_comm hc a a' m m') _

variable (K) in
/-- **The separation of a block of letters**: the linear map `Δ : F → S ⊗ F` that maps every polynomial `f` in all
letters to the corresponding polynomial in the variables of the block, which are the variables of the first factor, and
in the other letters. -/
def separation (m₀ : ℤ) (hc : ∀ a r, c a = some r → par a = q r) :
    SymbolAlgebra K par →ₗ[K] ((Σ b, SymIndex q b) →₀ K) ⊗[K] SymbolAlgebra K par := (exists_separation m₀ hc).choose

variable (hc : ∀ a r, c a = some r → par a = q r)

/-- The separation maps the vacuum to `1 ⊗ |0⟩`. -/
theorem separation_vac : separation K m₀ hc (Voa.vac _) = Finsupp.single (symOne q) 1 ⊗ₜ Voa.vac _ :=
  (exists_separation m₀ hc).choose_spec.1

/-- The separation maps the creation operator `a₍ₘ₎` on `F` to the operator `blockOp` on `S ⊗ F`. -/
theorem separation_op (a : G) {m : ℤ} (hm : m < 0) (v : SymbolAlgebra K par) :
    separation K m₀ hc (Voa.op _ a m v) = blockOp K par q c m₀ a m (separation K m₀ hc v) :=
  (exists_separation m₀ hc).choose_spec.2 a m v hm

/-- **The separation of a block is injective.** Here `c' r` is the letter with the number `r`. -/
theorem separation_injective {c' : R → G} (hc' : ∀ a r, c a = some r ↔ a = c' r) :
    Function.Injective (separation K m₀ hc) := by
  -- the left inverse maps `u ⊗ f` to the value of the polynomial `u` at the operators of the block, applied to `f`
  let B : R → Module.End K (SymbolAlgebra K par) := fun r => Voa.op _ (c' r) m₀
  have hB : ∀ r, par (c' r) = q r := fun r => hc _ r ((hc' _ r).mpr rfl)
  have hB' : ∀ r r' v, B r (B r' v) = Parity.koszulSign K (q r) (q r') • B r' (B r v) := fun r r' v => by
    rw [← hB, ← hB]
    exact comm_op_op _ _ _ _ v
  let U : ((Σ b, SymIndex q b) →₀ K) ⊗[K] SymbolAlgebra K par →ₗ[K] SymbolAlgebra K par :=
    TensorProduct.lift (evalOp q B)
  have hU : ∀ a m z, U (blockOp K par q c m₀ a m z) = Voa.op _ a m (U z) := fun a m z => by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u f =>
      cases h : blockVar c m₀ a m with
      | none =>
        rw [blockOp_none h, TensorProduct.map_tmul]
        have h1 := mul_evalOp (B := B) (A := Voa.op _ a m) (s := par a) (fun r v => by
          rw [← hB]; exact comm_op_op _ _ _ _ v) u
        exact (LinearMap.congr_fun h1 f).symm
      | some r =>
        obtain ⟨rfl, h1⟩ := blockVar_eq_some.mp h
        obtain rfl := (hc' a r).mp h1
        rw [blockOp_some h, TensorProduct.map_tmul]
        exact LinearMap.congr_fun (evalOp_mulAll hB' r u) f
  refine Function.LeftInverse.injective (g := U) fun v => ?_
  refine Voa.linearMap_ext (f := U ∘ₗ separation K m₀ hc) (g := LinearMap.id) ?_ (fun a m v hm hv => ?_) v
  · rw [LinearMap.comp_apply, separation_vac]
    exact LinearMap.congr_fun (evalOp_one (B := B)) _
  · rw [LinearMap.comp_apply, separation_op hc a hm, hU]
    exact congrArg _ hv

/-! ### Operators that commute with the separation of a block -/

/-- **Derivations and the separation of a block.** Let `D` be an operator on `F` of the parity `π` that annihilates the
vacuum and whose supercommutator with every creation operator `a₍ₘ₎`, `m < 0`, is a combination `∑_b (A a m)_b b₍ₘ₎` of
letters `b` of the parity `|a| + π`. Let `E` be an operator on `S` with the corresponding properties for the variables
of the block. For `m = m₀` the combinations `A a m` are supposed to contain only letters of the block if `a` belongs to
the block, and no such letters otherwise. Then the separation maps `D` to `E ⊗ 1 + (-1)^(π|·|) ⊗ D`. -/
theorem separation_derivation {π : Parity} {E : Module.End K ((Σ b, SymIndex q b) →₀ K)}
    {D : Module.End K (SymbolAlgebra K par)} {A : G → ℤ → G →₀ K} (hE0 : E (Finsupp.single (symOne q) 1) = 0)
    (hD0 : D (Voa.vac _) = 0)
    (hEs : ∀ s u, E ((symAll K q).signOp s u) = Parity.koszulSign K s π • (symAll K q).signOp s (E u))
    (hD : ∀ a m v, m < 0 → D (Voa.op _ a m v) = Parity.koszulSign K π (par a) • Voa.op _ a m (D v) +
      Finsupp.linearCombination K (fun b => Voa.op _ b m v) (A a m))
    (hA : ∀ a m, ∀ b ∈ (A a m).support, par b = par a + π)
    (hE : ∀ a r u, c a = some r → E (mulAll K q r u) = Parity.koszulSign K π (q r) • mulAll K q r (E u) +
      Finsupp.linearCombination K (fun b => (c b).elim 0 fun r => mulAll K q r u) (A a m₀))
    (hA1 : ∀ a r, c a = some r → ∀ b ∈ (A a m₀).support, c b ≠ none)
    (hA2 : ∀ a, c a = none → ∀ b ∈ (A a m₀).support, c b = none) (v : SymbolAlgebra K par) :
    separation K m₀ hc (D v) = TensorProduct.map E LinearMap.id (separation K m₀ hc v) +
      TensorProduct.map ((symAll K q).signOp π) D (separation K m₀ hc v) := by
  let Ê : Module.End K (((Σ b, SymIndex q b) →₀ K) ⊗[K] SymbolAlgebra K par) :=
    TensorProduct.map E LinearMap.id + TensorProduct.map ((symAll K q).signOp π) D
  have hÊ : ∀ u f, Ê (u ⊗ₜ f) = E u ⊗ₜ f + (symAll K q).signOp π u ⊗ₜ D f := fun _ _ => rfl
  have linComb_tmul : ∀ (l : G →₀ K) (g : G → (Σ b, SymIndex q b) →₀ K) (f : SymbolAlgebra K par),
      Finsupp.linearCombination K (fun b => g b ⊗ₜ[K] f) l = Finsupp.linearCombination K g l ⊗ₜ[K] f := fun l g f =>
    (((TensorProduct.mk K _ _).flip f).map_finsupp_linearCombination l).symm
  have linComb_tmul' : ∀ (l : G →₀ K) (u : (Σ b, SymIndex q b) →₀ K) (g : G → SymbolAlgebra K par),
      Finsupp.linearCombination K (fun b => u ⊗ₜ[K] g b) l = u ⊗ₜ[K] Finsupp.linearCombination K g l := fun l u g =>
    ((TensorProduct.mk K _ _ u).map_finsupp_linearCombination l).symm
  -- the commutation relations of the operator on `S ⊗ F` with the operators of the letters
  have key : ∀ a m z, m < 0 → Ê (blockOp K par q c m₀ a m z) =
      Parity.koszulSign K π (par a) • blockOp K par q c m₀ a m (Ê z) +
        Finsupp.linearCombination K (fun b => blockOp K par q c m₀ b m z) (A a m) := fun a m z hm => by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      have h1 : Finsupp.linearCombination K (fun b => blockOp K par q c m₀ b m (x + y)) (A a m) =
          Finsupp.linearCombination K (fun b => blockOp K par q c m₀ b m x) (A a m) +
            Finsupp.linearCombination K (fun b => blockOp K par q c m₀ b m y) (A a m) := by
        simp only [Finsupp.linearCombination_apply, map_add, smul_add, Finsupp.sum_add]
      rw [h1, map_add, map_add, hx, hy, map_add, map_add, smul_add]
      abel
    | tmul u f =>
      cases h : blockVar c m₀ a m with
      | none =>
        -- the operator `a₍ₘ₎` does not belong to the block and acts on the second factor
        have h1 : Finsupp.linearCombination K (fun b => blockOp K par q c m₀ b m (u ⊗ₜ[K] f)) (A a m) =
            (symAll K q).signOp (par a + π) u ⊗ₜ[K] Finsupp.linearCombination K (fun b => Voa.op _ b m f) (A a m) := by
          rw [← linComb_tmul', Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
          refine Finsupp.sum_congr fun b hb => ?_
          have h2 : blockVar c m₀ b m = none := blockVar_eq_none.mpr fun e => by
            subst e
            exact hA2 a (blockVar_eq_none.mp h rfl) b hb
          rw [blockOp_none h2, TensorProduct.map_tmul, hA a m b hb]
        rw [h1, blockOp_none h, TensorProduct.map_tmul, hÊ, hÊ, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
          hD a m f hm, hEs, signOp_signOp, signOp_signOp, Parity.koszulSign_comm K (par a), Parity.add_comm (par a) π]
        simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add]
        abel
      | some r =>
        -- the operator `a₍ₘ₎` belongs to the block and multiplies the first factor by the variable `r`
        obtain ⟨rfl, h2⟩ := blockVar_eq_some.mp h
        have h1 : Finsupp.linearCombination K (fun b => blockOp K par q c m b m (u ⊗ₜ[K] f)) (A a m) =
            Finsupp.linearCombination K (fun b => (c b).elim 0 fun r => mulAll K q r u) (A a m) ⊗ₜ[K] f := by
          rw [← linComb_tmul, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
          refine Finsupp.sum_congr fun b hb => ?_
          obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.mp (hA1 a r h2 b hb)
          rw [blockOp_some (blockVar_eq_some.mpr ⟨rfl, hr'⟩), TensorProduct.map_tmul, hr']
          rfl
        rw [h1, blockOp_some h, TensorProduct.map_tmul, hÊ, hÊ, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
          hE a r u h2, symAll_signOp_mulAll, hc a r h2]
        simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', smul_add, LinearMap.id_apply]
        abel
  -- both sides agree on the vacuum and have the same commutation relations with the creation operators
  change separation K m₀ hc (D v) = Ê (separation K m₀ hc v)
  refine Voa.linearMap_ext (M := ((Σ b, SymIndex q b) →₀ K) ⊗[K] SymbolAlgebra K par)
    (f := LinearMap.comp (separation K m₀ hc) D) (g := LinearMap.comp Ê (separation K m₀ hc)) ?_
      (fun a m v hm hv => ?_) v
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hD0, map_zero, separation_vac, hÊ, hE0, hD0,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply] at hv ⊢
    rw [hD a m v hm, map_add, map_smul, separation_op hc a hm, separation_op hc a hm, hv, key a m _ hm,
      LinearMap.map_finsupp_linearCombination]
    exact congrArg (fun g => _ + Finsupp.linearCombination K g (A a m)) (funext fun b => separation_op hc b hm v)

/-- **The weights and the separation of a block.** Let `w` be weights of the letters, and let `κ r` be the weight of the
creation operator of the block that belongs to the variable `r`. The operator of the weight multiplies every polynomial
of a given weight by its weight. The separation maps the operator of the weight on `F` to the sum of the operators of
the weights on `S` and on `F`. -/
theorem separation_energy (w : Weight (commOPE K par)) {κ : R → ℤ} (hκ : ∀ a r, c a = some r → w.deg a m₀ = κ r)
    (v : SymbolAlgebra K par) : separation K m₀ hc (w.energy v) =
      TensorProduct.map (wtOp K fun s : Σ b, SymIndex q b => ∑ i, (s.2.1 i : ℤ) * κ i) LinearMap.id
        (separation K m₀ hc v) + TensorProduct.map LinearMap.id w.energy (separation K m₀ hc v) := by
  have h0 : (symAll K q).signOp .even = LinearMap.id := LinearMap.ext (symAll K q).signOp_even
  rw [separation_derivation hc (π := .even) (D := w.energy)
    (E := wtOp K fun s : Σ b, SymIndex q b => ∑ i, (s.2.1 i : ℤ) * κ i)
    (A := fun a m => Finsupp.single a ((w.deg a m : ℤ) : K)) ?_ w.energy_vac ?_ ?_ ?_ ?_ ?_ ?_ v, h0]
  · rw [wtOp, Finsupp.linearCombination_single, one_smul]
    have h1 : ∑ i, (((symOne q).2.1 i : ℕ) : ℤ) * κ i = 0 := Finset.sum_eq_zero fun i _ => by
      change ((0 : ℕ) : ℤ) * κ i = 0
      simp
    rw [h1, Int.cast_zero, Finsupp.single_zero]
  · intro s u
    ext i
    rw [wtOp_apply, signOp_apply, Finsupp.smul_apply, signOp_apply, wtOp_apply, Parity.koszulSign_even_right,
      one_smul]
    ring
  · intro a m v _
    rw [Parity.koszulSign_even_left, one_smul, w.energy_op, Finsupp.linearCombination_single, add_comm]
  · intro a m b hb
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb), Parity.add_even]
  · intro a r u h
    rw [Parity.koszulSign_even_left, one_smul, Finsupp.linearCombination_single, wtOp_mulAll, hκ a r h, h]
    rfl
  · intro a r h b hb
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb), h]
    exact Option.some_ne_none r
  · intro a h b hb
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb), h]

end Separation

/-! ### Subspaces of polynomials in some of the letters -/

section Support

variable {K : Type*} [Field K] {G : Type*}

/-- **The polynomials in some of the letters**: the span of the products of the operators `a₍ₘ₎` with `(a, m) ∈ P`,
applied to the vacuum. -/
def letterSpan (D : LinearOPE K G) (P : Set (G × ℤ)) : Submodule K D.Voa :=
  Submodule.span K {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x ∈ P) ∧ v = Voa.word D l}

variable {D : LinearOPE K G} {P Q : Set (G × ℤ)}

/-- The subspace is stable under the operators `a₍ₘ₎` with `(a, m) ∈ P`. -/
theorem op_mem_letterSpan {a : G} {m : ℤ} (h : (a, m) ∈ P) {v : D.Voa} (hv : v ∈ letterSpan D P) :
    Voa.op D a m v ∈ letterSpan D P := by
  refine (Submodule.span_le (p := (letterSpan D P).comap (Voa.op D a m))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  exact Submodule.subset_span ⟨(a, m) :: l, List.forall_mem_cons.mpr ⟨h, hl⟩, rfl⟩

/-- The vacuum belongs to the subspace. -/
theorem vac_mem_letterSpan : Voa.vac D ∈ letterSpan D P := Submodule.subset_span ⟨[], by simp, rfl⟩

/-- Without letters there are only the multiples of the vacuum. -/
theorem letterSpan_empty : letterSpan D ∅ = Submodule.span K {Voa.vac D} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨l, hl, rfl⟩
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => hl x hx
    exact Submodule.mem_span_singleton_self _
  · rintro _ rfl
    exact vac_mem_letterSpan

variable {V F : Type*} [AddCommGroup V] [Module K V] [AddCommGroup F] [Module K F]

variable (V) in
/-- **The subspace `V ⊗ Q` of `V ⊗ F`** for a subspace `Q` of `F`. -/
def tensorIn (Q : Submodule K F) : Submodule K (V ⊗[K] F) := Submodule.map₂ (TensorProduct.mk K V F) ⊤ Q

/-- The pure tensors `u ⊗ f` with `f ∈ Q` belong to `V ⊗ Q`. -/
theorem tmul_mem_tensorIn {Q : Submodule K F} (u : V) {f : F} (hf : f ∈ Q) : u ⊗ₜ[K] f ∈ tensorIn V Q :=
  Submodule.apply_mem_map₂ _ Submodule.mem_top hf

/-- A subspace that contains the pure tensors `u ⊗ f` with `f ∈ Q` contains `V ⊗ Q`. -/
theorem tensorIn_le {Q : Submodule K F} {S : Submodule K (V ⊗[K] F)} (h : ∀ u, ∀ f ∈ Q, u ⊗ₜ[K] f ∈ S) :
    tensorIn V Q ≤ S := Submodule.map₂_le.mpr fun u _ f hf => h u f hf

/-- If the linear map `h : F → F'` maps `Q` to `Q'`, then `g ⊗ h` maps `V ⊗ Q` to `V' ⊗ Q'`. -/
theorem map_mem_tensorIn {V' F' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup F'] [Module K F']
    {Q : Submodule K F} {Q' : Submodule K F'} (g : V →ₗ[K] V') {h : F →ₗ[K] F'} (hh : ∀ f ∈ Q, h f ∈ Q') {z : V ⊗[K] F}
    (hz : z ∈ tensorIn V Q) : TensorProduct.map g h z ∈ tensorIn V' Q' :=
  tensorIn_le (S := (tensorIn V' Q').comap (TensorProduct.map g h)) (fun u f hf => by
    rw [Submodule.mem_comap, TensorProduct.map_tmul]
    exact tmul_mem_tensorIn _ (hh f hf)) hz

end Support

section SeparationSupport

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] {G : Type*} {par : G → Parity} {R : Type*} [Fintype R]
  [DecidableEq R] {q : R → Parity} {c : G → Option R} {m₀ : ℤ} (hc : ∀ a r, c a = some r → par a = q r)

/-- **The separation removes the letters of the block from the second factor.** Let `P` be a set of creation operators,
and let `Q` contain all elements of `P` that do not belong to the block. The separation maps the polynomials in the
elements of `P` to `S ⊗ F'`, where `F'` consists of the polynomials in the elements of `Q`. -/
theorem separation_mem {P Q : Set (G × ℤ)} (hP : ∀ x ∈ P, x.2 < 0)
    (hPQ : ∀ x ∈ P, blockVar c m₀ x.1 x.2 = none → x ∈ Q) {v : SymbolAlgebra K par}
    (hv : v ∈ letterSpan (commOPE K par) P) : separation K m₀ hc v ∈ tensorIn _ (letterSpan (commOPE K par) Q) := by
  refine (Submodule.span_le (p := (tensorIn _ (letterSpan (commOPE K par) Q)).comap (separation K m₀ hc))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  induction l with
  | nil =>
    rw [Voa.word_nil, separation_vac]
    exact tmul_mem_tensorIn _ vac_mem_letterSpan
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hl
    rw [Voa.word_cons, separation_op hc x.1 (hP x h1)]
    cases h : blockVar c m₀ x.1 x.2 with
    | none =>
      rw [blockOp_none h]
      exact map_mem_tensorIn _ (fun f hf => op_mem_letterSpan (hPQ x h1 h) hf) (ih h2)
    | some r =>
      rw [blockOp_some h]
      exact map_mem_tensorIn _ (fun f hf => hf) (ih h2)

end SeparationSupport

end VertexAlgebraTools
