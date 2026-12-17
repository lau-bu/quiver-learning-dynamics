# Divergence of Learning Dynamics and Compactification on Quiver Moduli

Siu-Cheong Lau, Boston University

This repository accompanies the paper. It contains the [Lean formalization](lean/README.md), runnable synthetic experiments, and the numerical records and checks for Tables 1–4. The section and result numbers refer to the accompanying manuscript.

[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/lau-bu/quiver-learning-dynamics.svg)](https://pragyaangaur.dev/paperlane/lean/lau-bu/quiver-learning-dynamics.html)
## Check the reported numbers

Run these commands from the repository root with Python 3.10 or later. The checks use the Python standard library. Leave assertions enabled.

```sh
python experiments/check_results.py
python experiments/check_regions.py
python experiments/check_initialization.py
```

The first script compares all 23 rows of Tables 1–4 with saved results and checks the recorded bounds for reconstruction and next-byte prediction. It reads the [three manuscript sections](experiments/sections) containing the reported values and rewrites the two summary files in [evidence](experiments/evidence). The other scripts check the 303 measured feature pairs, the sampled angles, and the initialization probabilities.

## Run the synthetic experiments in Section 9

Use a Python 3.12 environment. The version numbers in [requirements.txt](experiments/synthetic/requirements.txt) record the dependencies used for these runs.

```sh
python -m pip install -r experiments/synthetic/requirements.txt
python experiments/synthetic/language/demo_divergence_monitor.py
python experiments/synthetic/compact_sgd.py
python experiments/synthetic/synthetic_checks.py
```

Each program generates its own training samples. The archived CSV files provide a check on the first noisy trial. The scripts write results and plots under `experiments/synthetic/`.

| Experiment | Expected result |
| --- | --- |
| Figure 2, two-dimensional subspaces of four-dimensional space | All 16 runs from slope −1 trigger a warning at update 20. None of the 16 runs from +1 trigger one. For the first group, the median final loss is 1.394252 in the initial chart and 0.632867 after switching to orthonormal frames. |
| Line fitting with stochastic gradient descent | The median loss at 30,000 updates is 1.520704 in the initial chart and 0.033567 on the circle. |
| Noisy two-plane reconstruction | The median test error is 0.06184 in the initial chart and 0.02030 with either switching method. The script also runs a supplementary nonlinear example. |

## Verify the mathematical results

The [Lean guide](lean/README.md) links the paper's results to the corresponding declarations and lists external hypotheses and numerical checks. Install Lean through [elan](https://github.com/leanprover/elan). The project pins the Lean version and the Mathlib library revision.

```sh
cd lean
lake update
lake exe cache get
lake build
python audit.py
python check_case.py
python check_box.py
cd ..
```

## Scope of the real-data checks

The [records](experiments/evidence/records) include the selected BoolQ checkpoint and projected features, reconstruction certificates, and the next-byte training protocol and results. They support verification of reported quantities. The full real-data training pipelines, original corpora, pretrained model weights, and most checkpoints are outside this release.

For Appendix A, the following optional commands regenerate the interval calculations for BoolQ run 16 using the archived inputs. Run them in a working copy since they rewrite the interval reports.

```sh
python -m pip install numpy==2.5.5 python-flint==0.9.0
cd experiments/evidence/records
python language/start16_certificate.py
python language/start16_compact.py
```

These scripts verify the gradient-flow calculations. The recorded stochastic training runs provide separate experimental evidence.
