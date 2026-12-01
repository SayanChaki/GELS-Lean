# GELS-Lean

Lean 4 / Mathlib formalisation of the proved results in
*Rotations, Reflections and Patch Mosaics: Optimal Equivariant Denoisers for Diffusion Models*.

Status: builds with no errors, no `sorry`, and only the axioms `propext`, `Classical.choice`
and `Quot.sound`.

| | |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` (pinned in `lean-toolchain`) |
| Mathlib | commit `d014d2deeea6dd382f8b2a89208581f1b8843101` (pinned in `lakefile.toml`) |
| Size | 7 files, about 600 lines |
| Build time | ~1–3 min with the Mathlib cache; ~1 h if Mathlib is compiled from source |
| Disk | ~5 GB (mostly the Mathlib cache) |

---

## 1. Install Lean (once per machine)

Lean is installed through **elan**, its version manager. elan reads `lean-toolchain` and downloads
the exact compiler version on first use, so you never install Lean versions by hand.

**macOS / Linux**
```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
source ~/.elan/env          # or open a new terminal
elan --version              # check
```

**Windows (PowerShell)**
```powershell
curl -O --location https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
```

You also need `git` (Mathlib is fetched with it) and an internet connection for the first build.

## 2. Build and check the proofs

```bash
unzip gels-lean.zip && cd gels-lean
bash check.sh
```

`check.sh` runs four steps, which you can also run by hand:

```bash
lake exe cache get                   # 1. download prebuilt Mathlib (avoids a ~1 h compile)
lake build                           # 2. compile every proof
lake env lean GELS/AxiomCheck.lean   # 3. print the axioms each main theorem depends on
grep -rnw "sorry\|admit" GELS/        # 4. no placeholder proofs (prints nothing)
```

**Expected result**

* `lake build` ends with `Build completed successfully.` Linter warnings (such as unused section
  variables) are harmless. Any line starting with `error:` means the build failed.
* `AxiomCheck.lean` prints one line per theorem, each listing only these three axioms:
  ```
  'GELS.weighted_mean_minimizes' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  `local_equivariant_iff` does not even use `Classical.choice`. If any line shows `sorryAx`, a
  proof is incomplete.
* Step 4 prints nothing.

## 3. Browse the proofs in VS Code

1. Install VS Code and the extension **"Lean 4"** (publisher: leanprover).
2. Run steps 1–2 above once, so Mathlib is downloaded and built.
3. *File → Open Folder…* and select the `gels-lean` folder (the one containing `lakefile.toml`).
   Opening a single file or a parent folder does not work.
4. Open any file in `GELS/`. The **Lean Infoview** panel (`Ctrl/Cmd+Shift+Enter`) shows the goal
   state at the cursor. Hover over a name to see its type, and `Ctrl/Cmd`-click to jump to its
   definition.
5. Open `GELS/AxiomCheck.lean` to see the axiom report inline.

---

## 4. Paper statement → Lean theorem

| Paper | Lean declaration | File |
|---|---|---|
| **Lemma 1**: N-local + G-equivariant ⇔ one H-invariant patch function | `local_equivariant_iff` | `Characterization.lean` |
| **Thm 1**, step 2: an invariant F has the same risk under μ and the symmetrised μ̄ | `risk_symE_of_invariant`, `risk_symE_comp` | `Symmetrization.lean` |
| **Thm 1**, step 3: an invariant minimiser of the μ̄-risk is optimal in the invariant class | `minimizer_transfer` | `Symmetrization.lean` |
| **Thm 1**, step 4: a unique minimiser is invariant | `minimizer_invariant_of_unique` | `Symmetrization.lean` |
| **Thm 1**, Reynolds: group averaging never increases risk; an invariant minimiser exists | `sq_avg_le`, `reynolds_le`, `reynolds_invariant`, `exists_invariant_minimizer` | `Symmetrization.lean` |
| **Thm 1**, formula (1): the posterior mean (softmax over the bank) minimises the mixture risk | `weighted_sq_identity`, `weighted_mean_minimizes`, `posteriorMean_optimal`, `gaussian_weights_pos` | `WeightedMean.lean` |
| **Cor 1(1)**: G-ELS on D = ELS on H·D | `bank_sum_eq`, `gels_eq_els_augmented` | `Augmentation.lean` |
| **Cor 1(2)**: the DDIM sampler driven by G-ELS is G-equivariant | `ddim_sampler_equivariant` | `Generation.lean` |
| **Cor 1(3)**, equality: an H-closed bank gives the same posterior | `posterior_eq_of_closed` | `Corollary3.lean` |
| **Cor 1(3)**, strictness: R(ELS) < R(G-ELS) *when the two predictors differ* | `strict_of_unique` (takes `ystar ≠ xstar` as a hypothesis) | `Corollary3.lean` |
| **Lemma 2**: same iterates with and without rotated inputs, for any deterministic update rule | `run_aug` | `Claim2.lean` |
| **Lemma 2**, full batch: risk on H·D = \|H\| × risk on D | `empirical_risk_aug` | `Claim2.lean` |
| **Lemma 2**, Gram: invariant-kernel Gram on H·D = K_D ⊗ 𝟙𝟙ᵀ | `gram_aug_eq_kronecker` | `Claim2.lean` |

`GELS.lean` imports every file; `GELS/AxiomCheck.lean` prints the axiom report.

## 5. Trust boundary: what is modelled rather than formalised

* **Expectations are abstract.** Risks use an expectation functional `E` (monotone, and linear where
  needed) instead of a Lebesgue integral, so integrability side conditions are not tracked.
* **Gaussian-mixture form.** The step from Gaussian-noise risk to the weighted form
  `E[∑ₖ aₖ(π)(F π − cₖ)²]` (Bayes and Fubini) is the modelling assumption. Everything after it is
  proved.
* **Law-level statements** ("the generated distribution is G-invariant", "SGD trajectories agree in
  distribution") are proved in their pathwise forms. Passing to laws needs measure theory that is not
  formalised here.
* **Lemma 2 is pathwise in the noisy input.** `run_aug` replaces each element of each minibatch by an
  H-transform of the *noisy* input, in the same order. With noise drawn independently of the
  rotation, the paper's equality in distribution follows from the noise being isotropic, which is
  not formalised.
* **Groups are abstract.** `H` is any group acting by additive automorphisms on any additive group
  `Ω`. p4m acting on `ZMod L × ZMod L` is an instance, not built explicitly.
* **Uniqueness and real-analyticity are hypotheses.** Theorem 1's uniqueness of the continuous
  minimiser, and the fact that differing posteriors differ on an open set, are argued in the paper
  but enter the Lean statements as hypotheses (`huniq`, `hne`).

## 6. Not formalised

Conjecture 1 (memorisation time ∝ number of distinct patches) and all experimental results.
`gram_aug_eq_kronecker` is the structural fact a spectral proof of the conjecture would start from.

---

## Troubleshooting

| Symptom | Fix |
|---|---|
| `lake: command not found` | Run `source ~/.elan/env` or open a new terminal. |
| `error: no configuration file with a supported extension` | You are not in the `gels-lean` folder; `cd` into the folder containing `lakefile.toml`. |
| `lake build` starts compiling thousands of Mathlib files | `lake exe cache get` was skipped or failed; stop with Ctrl-C, run it, then rebuild. |
| `cache get` fails or hangs behind a proxy / firewall | Retry on another network, or let `lake build` compile Mathlib from source (~1 h). |
| VS Code shows "Imports are out of date" or red underlines on `import Mathlib…` | Run `lake build` in the terminal, then in VS Code: *Command Palette → Lean 4: Restart Server*. |
| VS Code: "file is not part of a Lean project" | Open the `gels-lean` **folder** (not a file or a parent folder). |
| Disk full during `cache get` | The cache needs ~5 GB; free space or set `ELAN_HOME` / the project path on a larger disk. |
| Want to rebuild from scratch | `rm -rf .lake && bash check.sh` |
