import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.AddTorsor.Basic

namespace SciLean

/-!
# Derivative of maps between affine spaces (torsors over normed spaces)

For a map `f : P → Q` between `AddTorsor`s `P`, `Q` modeled on normed spaces `V`, `W`,
there is no meaningful notion of "`f x`" living in a vector space, so the ordinary Fréchet
derivative `HasFDerivAt` does not directly apply. However the *difference* of two points of a
torsor lives in the model space, so a derivative still makes sense: it is the continuous linear
map `f' : V →L[𝕜] W` describing how an infinitesimal displacement `v` of the base point `p`
translates into a displacement of the image `f p`.

The crucial observation is that this derivative is defined purely through the model vector spaces
`V` and `W`; the torsors `P`, `Q` need carry *no* topology, norm, or metric of their own. We
therefore localize `f` at `p` to the map
`v ↦ f (v +ᵥ p) -ᵥ f p : V → W`
which sends `0` to `0`, and ask for it to be Fréchet differentiable at `0`.

When `P = V` and `Q = W` (a normed space viewed as a torsor over itself) this recovers the
ordinary `HasFDerivAt`, see `hasTorsorFDerivAt_iff_hasFDerivAt`.
-/

section Defs

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {Q : Type*} [AddTorsor W Q]

/-- The map `f : P → Q` between affine spaces (torsors over the normed spaces `V` and `W`) has
derivative `f' : V →L[𝕜] W` at the point `p : P`.

This is defined by transporting `f` to the model vector spaces: the localized map
`v ↦ f (v +ᵥ p) -ᵥ f p` goes `V → W`, fixes the origin, and is required to be Fréchet
differentiable at `0` with derivative `f'`. -/
def HasTorsorFDerivAt (f : P → Q) (f' : V →L[𝕜] W) (p : P) : Prop :=
  HasFDerivAt (fun v => f (v +ᵥ p) -ᵥ f p) f' 0

/-- The torsor derivative of `f : P → Q` at `p : P`, as a continuous linear map `V →L[𝕜] W`
between the model spaces.

Like `fderiv`, this is `0` when `f` is not differentiable at `p`, and it agrees with the
honest derivative whenever one exists (`HasTorsorFDerivAt.torsorFDeriv`). -/
noncomputable def torsorFDeriv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W] (f : P → Q) (p : P) : V →L[𝕜] W :=
  fderiv 𝕜 (fun v => f (v +ᵥ p) -ᵥ f p) 0

end Defs

section Lemmas

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {Q : Type*} [AddTorsor W Q]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  {R : Type*} [AddTorsor U R]

/-- If `f` has torsor derivative `f'` at `p`, then `torsorFDeriv` returns exactly `f'`. -/
theorem HasTorsorFDerivAt.torsorFDeriv {f : P → Q} {f' : V →L[𝕜] W} {p : P}
    (hf : HasTorsorFDerivAt f f' p) : torsorFDeriv 𝕜 f p = f' :=
  hf.fderiv

/-- The torsor derivative is unique. -/
theorem HasTorsorFDerivAt.unique {f : P → Q} {f₀' f₁' : V →L[𝕜] W} {p : P}
    (h₀ : HasTorsorFDerivAt f f₀' p) (h₁ : HasTorsorFDerivAt f f₁' p) : f₀' = f₁' :=
  HasFDerivAt.unique h₀ h₁

/-- Chain rule: if `f : P → Q` has torsor derivative `f'` at `p` and `g : Q → R` has torsor
derivative `g'` at `f p`, then `g ∘ f` has torsor derivative `g'.comp f'` at `p`. -/
theorem HasTorsorFDerivAt.comp {f : P → Q} {g : Q → R} {f' : V →L[𝕜] W} {g' : W →L[𝕜] U} {p : P}
    (hg : HasTorsorFDerivAt g g' (f p)) (hf : HasTorsorFDerivAt f f' p) :
    HasTorsorFDerivAt (fun x => g (f x)) (g'.comp f') p := by
  -- Localized at `p`, the composite `x ↦ g (f x)` becomes the composite of the two localized
  -- maps: `(w ↦ g (w +ᵥ f p) -ᵥ g (f p)) ∘ (v ↦ f (v +ᵥ p) -ᵥ f p)`, using `vsub_vadd`.
  have hcomp : (fun v : V => g (f (v +ᵥ p)) -ᵥ g (f p))
      = (fun w : W => g (w +ᵥ f p) -ᵥ g (f p)) ∘ (fun v : V => f (v +ᵥ p) -ᵥ f p) := by
    funext v; simp [vsub_vadd]
  rw [HasTorsorFDerivAt, hcomp]
  apply HasFDerivAt.comp
  · -- outer map differentiable at the inner map's value at `0`, which reduces to `0`
    simpa using hg
  · exact hf

/-- A constant map has zero torsor derivative. -/
theorem hasTorsorFDerivAt_const (q : Q) (p : P) :
    HasTorsorFDerivAt (fun _ : P => q) (0 : V →L[𝕜] W) p := by
  unfold HasTorsorFDerivAt
  simpa using (hasFDerivAt_const (0 : W) (0 : V))

/-- The identity map has the identity as its torsor derivative. -/
theorem hasTorsorFDerivAt_id (p : P) :
    HasTorsorFDerivAt (fun x : P => x) (ContinuousLinearMap.id 𝕜 V) p := by
  unfold HasTorsorFDerivAt
  have : (fun v => (v +ᵥ p) -ᵥ p) = (fun v : V => v) := by
    funext v; simp [vadd_vsub]
  rw [this]
  simpa using hasFDerivAt_id (0 : V)

/-- The first projection `P × Q → P` has the first projection as its torsor derivative. -/
theorem hasTorsorFDerivAt_fst (p : P × Q) :
    HasTorsorFDerivAt (Prod.fst : P × Q → P) (ContinuousLinearMap.fst 𝕜 V W) p := by
  unfold HasTorsorFDerivAt
  have : (fun v : V × W => (v +ᵥ p).1 -ᵥ p.1) = (fun v : V × W => v.1) := by
    funext v; simp [vadd_vsub]
  rw [this]
  exact hasFDerivAt_fst

/-- The second projection `P × Q → Q` has the second projection as its torsor derivative. -/
theorem hasTorsorFDerivAt_snd (p : P × Q) :
    HasTorsorFDerivAt (Prod.snd : P × Q → Q) (ContinuousLinearMap.snd 𝕜 V W) p := by
  unfold HasTorsorFDerivAt
  have : (fun v : V × W => (v +ᵥ p).2 -ᵥ p.2) = (fun v : V × W => v.2) := by
    funext v; simp [vadd_vsub]
  rw [this]
  exact hasFDerivAt_snd

/-- If `f : P → Q` and `g : P → R` have torsor derivatives `f'` and `g'` at `p`, then the paired
map `x ↦ (f x, g x) : P → Q × R` has torsor derivative `f'.prod g'`. -/
theorem HasTorsorFDerivAt.prod {f : P → Q} {g : P → R} {f' : V →L[𝕜] W} {g' : V →L[𝕜] U} {p : P}
    (hf : HasTorsorFDerivAt f f' p) (hg : HasTorsorFDerivAt g g' p) :
    HasTorsorFDerivAt (fun x => (f x, g x)) (f'.prod g') p := by
  unfold HasTorsorFDerivAt at *
  have : (fun v : V => (f (v +ᵥ p), g (v +ᵥ p)) -ᵥ (f p, g p))
       = (fun v : V => (f (v +ᵥ p) -ᵥ f p, g (v +ᵥ p) -ᵥ g p)) := by
    funext v; simp
  rw [this]
  exact hf.prodMk hg

/-- Evaluation rule (analogue of `apply_rule`): on the function-space torsor `I → P` (modeled on
`I → V`), evaluation at `i` has the coordinate projection as its torsor derivative. -/
theorem hasTorsorFDerivAt_eval {I : Type*} [Fintype I] (i : I) (p : I → P) :
    HasTorsorFDerivAt (fun x : I → P => x i)
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : I => V) i) p := by
  unfold HasTorsorFDerivAt
  have : (fun v : I → V => (v +ᵥ p) i -ᵥ p i) = (fun v : I → V => v i) := by
    funext v
    show (v i +ᵥ p i) -ᵥ p i = v i
    rw [vadd_vsub]
  rw [this]
  exact hasFDerivAt_apply i 0

/-- Pi rule (analogue of `pi_rule`): if every component `f · i : P → Q` has torsor derivative
`f' i` at `p`, then the `I → Q`-valued map `f` (with `I → Q` modeled on `I → W`) has torsor
derivative `ContinuousLinearMap.pi f'`. -/
theorem hasTorsorFDerivAt_pi {I : Type*} [Fintype I]
    (f : P → I → Q) {f' : I → (V →L[𝕜] W)} {p : P}
    (hf : ∀ i, HasTorsorFDerivAt (fun x => f x i) (f' i) p) :
    HasTorsorFDerivAt f (ContinuousLinearMap.pi f') p := by
  unfold HasTorsorFDerivAt at *
  rw [show (fun v : V => f (v +ᵥ p) -ᵥ f p)
        = (fun v i => f (v +ᵥ p) i -ᵥ f p i) from rfl]
  exact hasFDerivAt_pi.mpr hf

/-- Torsor `+ᵥ` rule: if `g : P → W` (into the model space `W` of `Q`) has torsor derivative `g'`
and `h : P → Q` has torsor derivative `h'` at `p`, then `x ↦ g x +ᵥ h x : P → Q` has torsor
derivative `g' + h'`. -/
theorem HasTorsorFDerivAt.vadd {g : P → W} {h : P → Q} {g' h' : V →L[𝕜] W} {p : P}
    (hg : HasTorsorFDerivAt g g' p) (hh : HasTorsorFDerivAt h h' p) :
    HasTorsorFDerivAt (fun x => g x +ᵥ h x) (g' + h') p := by
  unfold HasTorsorFDerivAt at hg hh
  show HasFDerivAt
    (fun v : V => (g (v +ᵥ p) +ᵥ h (v +ᵥ p)) -ᵥ (g p +ᵥ h p)) (g' + h') 0
  have e : (fun v : V => (g (v +ᵥ p) +ᵥ h (v +ᵥ p)) -ᵥ (g p +ᵥ h p))
         = (fun v => (g (v +ᵥ p) -ᵥ g p) + (h (v +ᵥ p) -ᵥ h p)) := by
    funext v
    rw [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]
    simp only [vsub_eq_sub]; abel
  rw [e]
  exact HasFDerivAt.add hg hh

/-- Torsor `-ᵥ` rule: if `g h : P → Q` have torsor derivatives `g'` and `h'` at `p`, then
`x ↦ g x -ᵥ h x : P → W` (into the model space `W`) has torsor derivative `g' - h'`. -/
theorem HasTorsorFDerivAt.vsub {g h : P → Q} {g' h' : V →L[𝕜] W} {p : P}
    (hg : HasTorsorFDerivAt g g' p) (hh : HasTorsorFDerivAt h h' p) :
    HasTorsorFDerivAt (fun x => g x -ᵥ h x) (g' - h') p := by
  unfold HasTorsorFDerivAt at hg hh
  show HasFDerivAt
    (fun v : V => (g (v +ᵥ p) -ᵥ h (v +ᵥ p)) -ᵥ (g p -ᵥ h p)) (g' - h') 0
  have e : (fun v : V => (g (v +ᵥ p) -ᵥ h (v +ᵥ p)) -ᵥ (g p -ᵥ h p))
         = (fun v => (g (v +ᵥ p) -ᵥ g p) - (h (v +ᵥ p) -ᵥ h p)) := by
    funext v
    rw [vsub_eq_sub, sub_eq_sub_iff_add_eq_add, vsub_add_vsub_cancel, vsub_add_vsub_cancel]
  rw [e]
  exact HasFDerivAt.sub hg hh

/-- For a vector-space-valued map (codomain a normed space, viewed as a torsor over itself), the
torsor derivative at `p` is the ordinary Fréchet derivative of the translated map `v ↦ c (v +ᵥ p)`
at `0`. This bridges the torsor derivative to the standard `add`/`sub`/`mul`/… rules. -/
theorem hasTorsorFDerivAt_iff_comp_vadd {c : P → W} {c' : V →L[𝕜] W} {p : P} :
    HasTorsorFDerivAt c c' p ↔ HasFDerivAt (fun v => c (v +ᵥ p)) c' 0 := by
  unfold HasTorsorFDerivAt
  simp only [vsub_eq_sub, sub_eq_add_neg]
  exact hasFDerivAt_add_const_iff _

/-- Sum rule for vector-space-valued maps. -/
theorem HasTorsorFDerivAt.add {c d : P → W} {c' d' : V →L[𝕜] W} {p : P}
    (hc : HasTorsorFDerivAt c c' p) (hd : HasTorsorFDerivAt d d' p) :
    HasTorsorFDerivAt (fun x => c x + d x) (c' + d') p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hc hd ⊢
  exact hc.add hd

/-- Difference rule for vector-space-valued maps. -/
theorem HasTorsorFDerivAt.sub {c d : P → W} {c' d' : V →L[𝕜] W} {p : P}
    (hc : HasTorsorFDerivAt c c' p) (hd : HasTorsorFDerivAt d d' p) :
    HasTorsorFDerivAt (fun x => c x - d x) (c' - d') p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hc hd ⊢
  exact hc.sub hd

/-- Negation rule for vector-space-valued maps. -/
theorem HasTorsorFDerivAt.neg {c : P → W} {c' : V →L[𝕜] W} {p : P}
    (hc : HasTorsorFDerivAt c c' p) :
    HasTorsorFDerivAt (fun x => - c x) (- c') p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hc ⊢
  exact hc.neg

/-- Scalar multiplication rule: a scalar-valued map `a : P → 𝕜` times a vector-valued map
`b : P → W`. -/
theorem HasTorsorFDerivAt.smul {a : P → 𝕜} {b : P → W} {a' : V →L[𝕜] 𝕜} {b' : V →L[𝕜] W} {p : P}
    (ha : HasTorsorFDerivAt a a' p) (hb : HasTorsorFDerivAt b b' p) :
    HasTorsorFDerivAt (fun x => a x • b x) (a p • b' + a'.smulRight (b p)) p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at ha hb ⊢
  simpa using HasFDerivAt.smul (𝕜' := 𝕜) (F := W) ha hb

/-- Finite-sum rule: if each `f i : P → W` has torsor derivative `f' i` at `p`, then
`x ↦ ∑ i ∈ s, f i x` has torsor derivative `∑ i ∈ s, f' i`. -/
theorem HasTorsorFDerivAt.sum {ι : Type*} {s : Finset ι} {f : ι → P → W}
    {f' : ι → V →L[𝕜] W} {p : P}
    (hf : ∀ i ∈ s, HasTorsorFDerivAt (f i) (f' i) p) :
    HasTorsorFDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd]
  show HasFDerivAt (fun v : V => ∑ i ∈ s, f i (v +ᵥ p)) (∑ i ∈ s, f' i) 0
  exact HasFDerivAt.fun_sum (fun i hi => by
    rw [← hasTorsorFDerivAt_iff_comp_vadd]; exact hf i hi)

end Lemmas

section Algebra

/-! ## Multiplication over a normed algebra -/

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]
  {A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]

/-- Product rule for maps into a normed commutative algebra `A`. -/
theorem HasTorsorFDerivAt.mul {c d : P → A} {c' d' : V →L[𝕜] A} {p : P}
    (hc : HasTorsorFDerivAt c c' p) (hd : HasTorsorFDerivAt d d' p) :
    HasTorsorFDerivAt (fun x => c x * d x) (c p • d' + d p • c') p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hc hd ⊢
  simpa using hc.mul hd

/-- Power rule (natural exponent) for maps into a normed commutative algebra `A`. -/
theorem HasTorsorFDerivAt.pow {c : P → A} {c' : V →L[𝕜] A} {p : P} (n : ℕ)
    (hc : HasTorsorFDerivAt c c' p) :
    HasTorsorFDerivAt (fun x => c x ^ n) ((n • c p ^ (n - 1)) • c') p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hc ⊢
  simpa using HasFDerivAt.pow hc n

end Algebra

section Field

/-! ## Inversion and division over a normed field -/

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]

open ContinuousLinearMap in
/-- Inverse rule for maps into the field `𝕜`, away from zeros. -/
theorem HasTorsorFDerivAt.inv {c : P → 𝕜} {c' : V →L[𝕜] 𝕜} {p : P}
    (hc : HasTorsorFDerivAt c c' p) (hcp : c p ≠ 0) :
    HasTorsorFDerivAt (fun x => (c x)⁻¹)
      ((toSpanSingleton 𝕜 (-(c p ^ 2)⁻¹)).comp c') p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hc ⊢
  have hcp' : c ((0 : V) +ᵥ p) ≠ 0 := by simpa using hcp
  simpa [Function.comp_def] using (hasFDerivAt_inv hcp').comp (0 : V) hc

open ContinuousLinearMap in
/-- Quotient rule for maps into the field `𝕜`, away from zeros of the denominator. -/
theorem HasTorsorFDerivAt.div {c d : P → 𝕜} {c' d' : V →L[𝕜] 𝕜} {p : P}
    (hc : HasTorsorFDerivAt c c' p) (hd : HasTorsorFDerivAt d d' p) (hdp : d p ≠ 0) :
    HasTorsorFDerivAt (fun x => c x / d x)
      (c p • (toSpanSingleton 𝕜 (-(d p ^ 2)⁻¹)).comp d' + (d p)⁻¹ • c') p := by
  simp only [div_eq_mul_inv]
  exact hc.mul (hd.inv hdp)

/-- Power rule (integer exponent) for maps into the field `𝕜`, valid where `c p ≠ 0` or the
exponent is non-negative. -/
theorem HasTorsorFDerivAt.zpow {c : P → 𝕜} {c' : V →L[𝕜] 𝕜} {p : P} (n : ℤ)
    (hc : HasTorsorFDerivAt c c' p) (h : c p ≠ 0 ∨ 0 ≤ n) :
    HasTorsorFDerivAt (fun x => c x ^ n) (((n : 𝕜) * c p ^ (n - 1)) • c') p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hc ⊢
  have h' : c ((0 : V) +ᵥ p) ≠ 0 ∨ 0 ≤ n := by simpa using h
  have key := (hasDerivAt_zpow n (c ((0 : V) +ᵥ p)) h').hasFDerivAt.comp (0 : V) hc
  simp only [Function.comp_def, zero_vadd] at key ⊢
  convert key using 1
  ext v
  simp [mul_comm]

end Field

section InnerProductSpace

/-! ## Inner product and norm

These are differentiated over `ℝ` (the inner product and norm are only `ℝ`-differentiable), so the
base torsor `P` is modeled on a real normed space `V`. -/

open RealInnerProductSpace ContinuousLinearMap

variable
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Type*} [AddTorsor V P]
  {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Inner product rule: if `f g : P → E` have torsor derivatives `f'` and `g'` at `p` (over `ℝ`),
then `x ↦ ⟪f x, g x⟫` has torsor derivative `(fderivInnerCLM 𝕜 (f p, g p)).comp (f'.prod g')`. -/
theorem HasTorsorFDerivAt.inner {f g : P → E} {f' g' : V →L[ℝ] E} {p : P}
    (hf : HasTorsorFDerivAt (𝕜 := ℝ) f f' p) (hg : HasTorsorFDerivAt (𝕜 := ℝ) g g' p) :
    HasTorsorFDerivAt (𝕜 := ℝ) (fun x => inner 𝕜 (f x) (g x))
      ((fderivInnerCLM 𝕜 (f p, g p)).comp (f'.prod g')) p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hf hg ⊢
  simpa using HasFDerivAt.inner (𝕜 := 𝕜) hf hg

/-- Squared-norm rule: if `f : P → F` has torsor derivative `f'` at `p` (over `ℝ`), then
`x ↦ ‖f x‖ ^ 2` has torsor derivative `2 • (innerSL ℝ (f p)).comp f'`. -/
theorem HasTorsorFDerivAt.norm_sq {f : P → F} {f' : V →L[ℝ] F} {p : P}
    (hf : HasTorsorFDerivAt (𝕜 := ℝ) f f' p) :
    HasTorsorFDerivAt (𝕜 := ℝ) (fun x => ‖f x‖ ^ 2) (2 • (innerSL ℝ (f p)).comp f') p := by
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hf ⊢
  simpa using HasFDerivAt.norm_sq hf

/-- Norm rule: away from zeros, if `f : P → F` has torsor derivative `f'` at `p` (over `ℝ`), then
`x ↦ ‖f x‖` has torsor derivative `‖f p‖⁻¹ • (innerSL ℝ (f p)).comp f'`. -/
theorem HasTorsorFDerivAt.norm {f : P → F} {f' : V →L[ℝ] F} {p : P}
    (hf : HasTorsorFDerivAt (𝕜 := ℝ) f f' p) (h0 : f p ≠ 0) :
    HasTorsorFDerivAt (𝕜 := ℝ) (fun x => ‖f x‖) (‖f p‖⁻¹ • (innerSL ℝ (f p)).comp f') p := by
  have hfp : ‖f p‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hns := hf.norm_sq
  rw [hasTorsorFDerivAt_iff_comp_vadd] at hns ⊢
  have hx : ‖f ((0 : V) +ᵥ p)‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hfp
  have hsqrt := (Real.hasDerivAt_sqrt hx).hasFDerivAt.comp (0 : V) hns
  rw [Function.comp_def] at hsqrt
  have efun : (fun v : V => Real.sqrt (‖f (v +ᵥ p)‖ ^ 2)) = (fun v : V => ‖f (v +ᵥ p)‖) := by
    funext v; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [efun] at hsqrt
  convert hsqrt using 1
  ext v
  simp only [zero_vadd, Real.sqrt_sq (norm_nonneg (f p)), ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp
  ring

end InnerProductSpace

section NormedSpace

/-! ## Compatibility with the ordinary Fréchet derivative

A normed space `V` is a torsor over itself, with `+ᵥ = +` and `-ᵥ = -`. In that case the torsor
derivative coincides with the usual `HasFDerivAt`. -/

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- On a normed space (viewed as a torsor over itself) the torsor derivative is exactly the
ordinary Fréchet derivative. -/
theorem hasTorsorFDerivAt_iff_hasFDerivAt {f : V → W} {f' : V →L[𝕜] W} {x : V} :
    HasTorsorFDerivAt f f' x ↔ HasFDerivAt f f' x := by
  unfold HasTorsorFDerivAt
  simp only [vadd_eq_add, vsub_eq_sub, sub_eq_add_neg]
  rw [hasFDerivAt_add_const_iff (-(f x))]
  constructor
  · intro h
    have key : HasFDerivAt ((fun v => f (v + x)) ∘ (fun y => y - x))
        (f'.comp (ContinuousLinearMap.id 𝕜 V)) x := by
      apply HasFDerivAt.comp
      · simpa using h
      · exact (hasFDerivAt_id x).sub_const x
    simpa [Function.comp_def, sub_add_cancel] using key
  · intro h
    have key : HasFDerivAt (f ∘ (fun v => v + x))
        (f'.comp (ContinuousLinearMap.id 𝕜 V)) 0 := by
      apply HasFDerivAt.comp
      · simpa using h
      · exact (hasFDerivAt_id (0 : V)).add_const x
    simpa [Function.comp_def] using key

end NormedSpace
