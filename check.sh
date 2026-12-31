#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lean -t0 -DwarningAsError=true TwoMarks.lean
lake build
lake env lean -t0 -DwarningAsError=true BBWT/notes/Exposure.lean
lake env lean -t0 -DwarningAsError=true BBWT/notes/Slot.lean
lake env lean -t0 -DwarningAsError=true BBWT/notes/Tail.lean
python3 -B Audit2026/routes_tail.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/RowOrder.lean
python3 -B Audit2026/blocks_check.py
python3 -B Audit2026/runs_check.py
python3 -B Audit2026/seven_check.py
python3 -B Audit2026/exposure.py
python3 -B Audit2026/max_run.py
lake env lean -t0 -DwarningAsError=true Audit.lean
python3 -B verify.py
mkdir -p .lake/build/lib/lean/Parry
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/Parry/GapLift.olean Parry/GapLift.lean
lake env lean -t0 -DwarningAsError=true Parry/Delayed.lean
python3 -B Parry/factors.py
python3 -B Parry/shortest.py
python3 -B Parry/delayed.py
lake env lean -t0 -DwarningAsError=true Parry/PairCells.lean
python3 -B Parry/pair_check.py
lake env lean -t0 -DwarningAsError=true Sturmian/Edge.lean
python3 -B Sturmian/check.py
python3 -B Sturmian/tight.py
lake env lean -t0 -DwarningAsError=true Sturmian/Partners.lean
python3 -B Sturmian/partner_check.py
python3 -B Sturmian/extrema.py
python3 -B Sturmian/minimum.py
python3 -B Transversals/maximizers.py
lake env lean -t0 -DwarningAsError=true Transversals/Bridge.lean
lake env lean -t0 -DwarningAsError=true Transversals/Coverage.lean
python3 -B Transversals/check.py
lake env lean -t0 -DwarningAsError=true Transversals/Runner.lean
lake env lean -t0 -DwarningAsError=true Transversals/Ternary.lean
python3 -B Transversals/normal_check.py
lake env lean -t0 -DwarningAsError=true Transversals/Ranked.lean
python3 -B Transversals/shape_check.py
python3 -B Transversals/runner.py
lake env lean -t0 -DwarningAsError=true Transversals/Basis.lean
python3 -B Transversals/basis_check.py
python3 -B Transversals/rare_check.py
lake env lean -t0 -DwarningAsError=true Transversals/Online.lean
python3 -B Transversals/online_check.py
lake env lean -t0 -DwarningAsError=true Transversals/Compact.lean
python3 -B Transversals/compact_check.py
lake env lean -t0 -DwarningAsError=true Transversals/Joint.lean
python3 -B Audit2026/compact_check.py
python3 -B Audit2026/tails.py
python3 -B Audit2026/redundant.py
python3 -B Audit2026/tail_mutations.py
python3 -B Transversals/marked_check.py
lake env lean -t0 -DwarningAsError=true Transversals/Marked.lean
python3 -B Audit2026/grain.py
python3 -B Audit2026/centroid_check.py
python3 -B Audit2026/centroid_mutations.py
python3 -B Audit2026/marked_index.py
python3 -B Audit2026/deletion_check.py
python3 -B Audit2026/selection_check.py
python3 -B Transversals/containment_check.py
lake env lean -t0 -DwarningAsError=true Transversals/Inverse.lean
python3 -B Audit2026/oc_links.py
python3 -B Audit2026/occurrences.py
python3 -B ExactLength/check.py
python3 -B ExactLength/collection_check.py
python3 -B ExactLength/separate_check.py
lake env lean -t0 -DwarningAsError=true ExactLength/Separate.lean
mkdir -p .lake/build/lib/lean/ExactLength
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ExactLength/Prescribed.olean ExactLength/Prescribed.lean
lake env lean -t0 -DwarningAsError=true ExactLength/Tagged.lean
python3 -B ExactLength/prescribed_check.py
python3 -B ExactLength/ebf_ov_check.py
python3 -B ExactLength/rectangular_check.py
python3 -B ExactLength/masks_check.py
python3 -B ExactLength/explicit_check.py
python3 -B ExactLength/join_check.py
python3 -B ExactLength/product_check.py
mkdir -p .lake/build/lib/lean/ExactLength
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ExactLength/Contexts.olean ExactLength/Contexts.lean
lake env lean -t0 -DwarningAsError=true ExactLength/Stars.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ExactLength/Product.olean ExactLength/Product.lean
lake env lean -t0 -DwarningAsError=true ExactLength/Grid.lean
python3 -B ExactLength/scale.py
lake env lean -t0 -DwarningAsError=true ExactLength/Orthogonal.lean
lake env lean -t0 -DwarningAsError=true ExactLength/Tiles.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PeriodDoubling.olean PeriodDoubling.lean
mkdir -p .lake/build/lib/lean/PeriodDoubling
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PeriodDoubling/Factors.olean PeriodDoubling/Factors.lean
lake env lean -t0 -DwarningAsError=true PeriodDoubling/Projection.lean
python3 -B PeriodDoubling/check.py
python3 -B PeriodDoubling/factors.py
python3 -B PeriodDoubling/spectrum.py
python3 -B PeriodDoubling/triple_counts.py
python3 -B PeriodDoubling/flank_check.py
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PeriodDoubling/Interaction.olean PeriodDoubling/Interaction.lean
lake env lean -t0 -DwarningAsError=true PeriodDoubling/Peak.lean
python3 -B PeriodDoubling/peaks.py
python3 -B PeriodDoubling/interaction.py
lake env lean -t0 -DwarningAsError=true BBWTAudit.lean
lake env lean -t0 -DwarningAsError=true Audit2026/ProofBridge.lean
lake env lean -t0 -DwarningAsError=true BBWT/Jump.lean
python3 -B Audit2026/jump_check.py
python3 -B BBWT/verify_linear.py --max-length 7 --local-length 8 --random 100
python3 -B BBWT/stress.py
mkdir -p .lake/build/lib/lean/BBWT/notes
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/BBWT/notes/Descent.olean BBWT/notes/Descent.lean
lake env lean -t0 -DwarningAsError=true BBWT/notes/Five.lean
python3 -B BBWT/notes/four_cross.py
python3 -B BBWT/notes/descent.py
python3 -B BBWT/notes/period.py
python3 -B BBWT/notes/check_period.py
python3 -B Audit2026/gap_rank_check.py
python3 -B BBWT/notes/two_exceptions.py 32
python3 -B BBWT/notes/check_logic.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/Projection.lean
python3 -B Audit2026/projection.py
python3 -B BBWT/notes/three_lower.py
python3 -B BBWT/notes/check_affine.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/Sparse.lean
python3 -B BBWT/notes/diameter_check.py
python3 -B BBWT/notes/four_finite.py --quick
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/BBWT/notes/Collisions.olean BBWT/notes/Collisions.lean
lake env lean -t0 -DwarningAsError=true Audit2026/RawCuts.lean
python3 -B Audit2026/four_scope.py
python3 -B BBWT/notes/collisions.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/GapCode.lean
python3 -B BBWT/notes/exception_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/Optimal.lean
python3 -B BBWT/notes/optimal_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/RotationIndex.lean
python3 -B BBWT/notes/rotation_index_check.py
lake env lean -t0 -DwarningAsError=true Audit2026/Trailing.lean
python3 -B Audit2026/rotation_fast_check.py
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/BBWT/notes/SubstringRuns.olean BBWT/notes/SubstringRuns.lean
python3 -B BBWT/notes/substring_runs_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/RunProduct.lean
python3 -B BBWT/notes/run_product_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/OutputRuns.lean
python3 -B BBWT/notes/output_runs_check.py
lake env lean -t0 -DwarningAsError=true Audit2026/Gaps.lean
python3 -B Audit2026/grid_check.py
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/BBWT/notes/BWDistance.olean BBWT/notes/BWDistance.lean
lake env lean -t0 -DwarningAsError=true Audit2026/Capped.lean
python3 -B BBWT/notes/bw_distance_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/BijectiveSensitivity.lean
python3 -B BBWT/notes/bijective_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/EditWindow.lean
python3 -B BBWT/notes/edit_window_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/Oscillation.lean
python3 -B BBWT/notes/oscillation_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/SuffixPaths.lean
python3 -B BBWT/notes/suffix_paths_check.py
python3 -B BBWT/notes/prepend_check.py
lake env lean -t0 -DwarningAsError=true Audit2026/Universal.lean
python3 -B Audit2026/edit_check.py
python3 -B Audit2026/envelope_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/DequeIndex.lean
python3 -B BBWT/notes/deque_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/Switch.lean
python3 -B BBWT/notes/switch_check.py
lake env lean -t0 -DwarningAsError=true Audit2026/Probe.lean
python3 -B Audit2026/probe_check.py
python3 -B Audit2026/excess_check.py
python3 -B BBWT/notes/cut_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/CutIndex.lean
python3 -B BBWT/notes/cut_index_check.py
python3 -B BBWT/notes/fragment_sa_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/Tradeoff.lean
python3 -B BBWT/notes/tradeoff_check.py
lake env lean -t0 -DwarningAsError=true DynamicBWT/Profile.lean
lake env lean -t0 -DwarningAsError=true DynamicBWT/Replay.lean
python3 -B DynamicBWT/epochs_check.py
python3 -B DynamicBWT/lengths_check.py
python3 -B DynamicBWT/attainment.py
python3 -B DynamicBWT/controls.py
python3 -B DynamicBWT/check.py
lake env lean -t0 -DwarningAsError=true DynamicBWT/Corners.lean
python3 -B DynamicBWT/corners_check.py
python3 -B -m DynamicBWT.cut_queries_check
lake env lean -t0 -DwarningAsError=true DynamicBWT/Batch.lean
python3 -B DynamicBWT/batch_check.py
python3 -B DynamicBWT/bands_check.py
lake env lean -t0 -DwarningAsError=true DynamicBWT/Spread.lean
python3 -B DynamicBWT/spread_check.py
mkdir -p .lake/build/lib/lean/Audit2026
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/Audit2026/Context.olean Audit2026/Context.lean
lake env lean -t0 -DwarningAsError=true DynamicBWT/Rare.lean
python3 -B DynamicBWT/rare_check.py
python3 -B DynamicBWT/gaps_check.py
python3 -B DynamicBWT/face_check.py
python3 -B DynamicBWT/tiles_check.py
lake env lean -t0 -DwarningAsError=true DynamicBWT/Pulse.lean
python3 -B DynamicBWT/weight_check.py
lake env lean -t0 -DwarningAsError=true Audit2026/rotation/Blocks.lean
python3 -B Audit2026/rotation/marks.py
python3 -B Audit2026/rotation/slots.py
python3 -B Audit2026/rotation/blocks.py
python3 -B Audit2026/rotation/events.py
