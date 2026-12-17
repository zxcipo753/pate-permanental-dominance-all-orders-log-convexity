#!/usr/bin/env python3
"""Audit the PateAllOrders Lean 4 source and replay closed proof terms in independent kernels."""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "PateAllOrders"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"(?:\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b|set_option\s+linter\.)"
)
PRINT = re.compile(r"^#print axioms ([.\w']+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([.\w']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([.\w']+)' does not depend on any axioms")
KERNEL_REPORTS = {
    "leanchecker": ROOT / "leanchecker_report.txt",
    "leanchecker-paranoid": ROOT / "leanchecker_paranoid_report.txt",
}
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

PAPER = (
    "real_log_convexity",
    "quantitative_curvature",
    "pate_all_orders",
    "yuan_parrilo",
    "real_comparisons",
    "fixed_positive_rays",
    "resolvent_slope",
    "unified_curvature",
    "unified_fixed_positive_rays",
    "resolvent_slope_triangle",
    "weighted_sphere",
    "conditional_centering",
    "origin_curvature_formula",
    "negative_powers_and_inversion",
    "reciprocal_representation",
    "sphere_maximum_decay",
)
COMPONENTS = (
    "monomial_pairing", "gaussian_matching", "sphere_limit_and_equality",
    "polar_integration", "first_center", "zero_entry_case",
    "extreme_grams", "log_variance", "unconditional_power_ranges",
    "small_rank_convexity", "low_rank_midpoints", "growth_from_convexity",
    "curvature_coefficient", "scalar_margin", "multiplier_cost",
    "inverse_integer", "gamma_kernel", "radial_bounds",
    "integrated_margin", "inverse_real_exponents", "ray_deficits",
    "ray_variance_identity", "resolvent_integration", "hilbert_variance_test",
    "variance_criterion", "isolated_factor", "successive_ratios",
    "diagonal_limits",
)
AUXILIARY = (
    "Bargmann.F_pos", "Bargmann.K_X", "Bargmann.K_X_zero",
    "Bargmann.K_add", "Bargmann.K_empty", "Bargmann.K_line",
    "Bargmann.K_linear", "Bargmann.K_next", "Bargmann.K_nn",
    "Bargmann.K_one", "Bargmann.K_scale", "Bargmann.K_succ",
    "Bargmann.K_sum", "Bargmann.K_sum_g", "Bargmann.K_sum_p",
    "Bargmann.K_top", "Bargmann.K_two", "Bargmann.K_unit",
    "Bargmann.K_zero", "Bargmann.K_zero'", "Bargmann.W_floor",
    "Bargmann.W_next", "Bargmann.W_symm", "Bargmann.W_top",
    "Bargmann.along_factor", "Bargmann.apply_ann", "Bargmann.apply_ann'",
    "Bargmann.arrow_sum", "Bargmann.center_one", "Bargmann.centered",
    "Bargmann.centered_size", "Bargmann.constant_of", "Bargmann.coordinate_bound",
    "Bargmann.coordinate_energy", "Bargmann.coordinate_ip", "Bargmann.cross_center",
    "Bargmann.cross_comm", "Bargmann.cross_cs", "Bargmann.cross_one",
    "Bargmann.cross_self", "Bargmann.cross_sub", "Bargmann.cs",
    "Bargmann.d_hom", "Bargmann.d_line", "Bargmann.d_line_prod",
    "Bargmann.defect_zero", "Bargmann.deficit_integer", "Bargmann.degree_ip",
    "Bargmann.diff_add", "Bargmann.diff_bound", "Bargmann.diff_const",
    "Bargmann.diff_hom", "Bargmann.diff_line", "Bargmann.diff_mul",
    "Bargmann.diff_part", "Bargmann.diff_powers", "Bargmann.diff_prod",
    "Bargmann.diff_raised", "Bargmann.diff_scale", "Bargmann.energy_eq",
    "Bargmann.entry_self", "Bargmann.erased", "Bargmann.euler_eq",
    "Bargmann.exists_ann", "Bargmann.factor_rigidity", "Bargmann.five_arith",
    "Bargmann.five_cross", "Bargmann.five_projection", "Bargmann.five_start",
    "Bargmann.flip", "Bargmann.four_arith", "Bargmann.four_cross",
    "Bargmann.four_projection", "Bargmann.four_start", "Bargmann.gamma_bound",
    "Bargmann.gamma_diag", "Bargmann.gamma_eq", "Bargmann.gamma_symm",
    "Bargmann.gamma_trace", "Bargmann.grad_eval", "Bargmann.hits_purity",
    "Bargmann.insert_other", "Bargmann.insert_self", "Bargmann.inverse_weight",
    "Bargmann.ip_add", "Bargmann.ip_gram", "Bargmann.ip_integral",
    "Bargmann.ip_nat", "Bargmann.ip_nat'", "Bargmann.ip_one",
    "Bargmann.ip_prod_aux", "Bargmann.ip_scale", "Bargmann.ip_scale'",
    "Bargmann.ip_sub", "Bargmann.ip_sum", "Bargmann.ip_sum'",
    "Bargmann.ip_zero", "Bargmann.isotropic", "Bargmann.lift_d",
    "Bargmann.lift_eval", "Bargmann.lift_free", "Bargmann.lin_hom",
    "Bargmann.lin_remove", "Bargmann.line_adj", "Bargmann.line_norm",
    "Bargmann.lower", "Bargmann.many_cs", "Bargmann.markTwo_mono",
    "Bargmann.marked_wick_aux", "Bargmann.mass_eq", "Bargmann.multiple_norm",
    "Bargmann.norm_powers", "Bargmann.part_all", "Bargmann.part_mul",
    "Bargmann.part_remove", "Bargmann.part_step", "Bargmann.polynomial_weight",
    "Bargmann.power_criterion", "Bargmann.power_ip", "Bargmann.projection_error",
    "Bargmann.projection_one", "Bargmann.projection_two", "Bargmann.projection_zero",
    "Bargmann.raise", "Bargmann.raw_ratio", "Bargmann.re_cs",
    "Bargmann.remainder_sign", "Bargmann.remainder_succ", "Bargmann.remainder_zero",
    "Bargmann.residual_ip", "Bargmann.residual_norm", "Bargmann.rest_card",
    "Bargmann.rest_criterion", "Bargmann.size_nn", "Bargmann.sq_cast",
    "Bargmann.sq_faithful", "Bargmann.sq_nn", "Bargmann.sq_sub",
    "Bargmann.sum_test", "Bargmann.tr_center", "Bargmann.variational",
    "Bargmann.weight_factor", "Contractions.B_pos", "Contractions.charge",
    "Contractions.coeff_bound", "Contractions.column_invariance", "Contractions.eliminate_five",
    "Contractions.eliminate_four", "Contractions.group_hits", "Contractions.hits_le",
    "Contractions.hits_swap", "Contractions.hits_total", "Contractions.loss_step",
    "Contractions.marked_total", "Contractions.normalized_marked", "Contractions.normalized_total",
    "Contractions.quartic_budget", "Contractions.quartic_ratios", "Contractions.quintic_budget",
    "Contractions.quintic_step", "Contractions.square_completion", "Contractions.tail_step",
    "Contractions.unmarked_total", "Cuts.choices_card", "Cuts.cut_diagonal",
    "Cuts.cut_trace", "Cuts.excess_nonneg", "Cuts.first_block",
    "Cuts.glue_injective", "Cuts.glue_left", "Cuts.laplace",
    "Cuts.mixed_words", "Cuts.permanent_two", "Cuts.product_trace_bound",
    "Cuts.purity", "Cuts.route_inl", "Cuts.route_inr",
    "Cuts.route_l", "Cuts.route_prod_left", "Cuts.route_prod_right",
    "Cuts.route_r", "Cuts.route_sep", "Cuts.second_block",
    "Cuts.size", "Cuts.slice_card", "Cuts.splice_self",
    "Cuts.splice_wick", "Cuts.split_left", "Cuts.split_sep",
    "Cuts.trace_square", "Cuts.twoBlocks_permanent", "Cuts.two_copy_permanent",
    "Cuts.two_copy_trace", "Cuts.two_site_difference", "Cuts.two_site_expansion",
    "Cuts.two_site_tensor", "Cuts.wick_rank", "Cuts.wick_reverse",
    "D_cast", "F_blocks", "F_one",
    "F_zero", "Fock.Hdet_continuous", "Fock.Hdet_eq_gram",
    "Fock.Hdet_exponential_decay", "Fock.Hdet_lower_of_indep", "Fock.Hdet_pos",
    "Fock.Hdet_upper_on_box", "Fock.Hmat_posDef", "Fock.Hmat_quad",
    "Fock.Q_ray_pos", "Fock.Q_ray_zero", "Fock.R_ray_isGreatest",
    "Fock.R_ray_pos", "Fock.U_nonneg", "Fock.U_ray_ge",
    "Fock.U_ray_pos", "Fock.affine_positive", "Fock.align_gram",
    "Fock.align_pair", "Fock.all_nonzero", "Fock.angular_limit",
    "Fock.angular_ray_limit", "Fock.area_open_pos", "Fock.area_pos",
    "Fock.asymptotic_slope", "Fock.bump_degree", "Fock.bump_kernel",
    "Fock.bump_mon", "Fock.bump_weight", "Fock.circle_avg_log_norm",
    "Fock.circle_avg_prod_ge", "Fock.coherent_pair", "Fock.conditional_centering",
    "Fock.conjugate_shift", "Fock.constant_variance", "Fock.continuous_log",
    "Fock.continuous_log_convexity", "Fock.continuous_rank", "Fock.convex_by_second",
    "Fock.convex_mass", "Fock.convex_ray", "Fock.copy_power",
    "Fock.count_pairs", "Fock.cov_log_pair", "Fock.curvature_assembly",
    "Fock.curvature_identity", "Fock.curvature_theorem", "Fock.deficit_diagonal",
    "Fock.deficit_isolated", "Fock.deficit_rank_one", "Fock.deficit_real",
    "Fock.degree_word", "Fock.density_expansion", "Fock.density_integral_one",
    "Fock.detZ_integrable_of_rankDomain", "Fock.detZ_poly_integrable_of_rankDomain", "Fock.detZ_pos_of_rankDomain",
    "Fock.diagonal_integral", "Fock.diagonal_kernel", "Fock.diagonal_log",
    "Fock.diagonal_ray", "Fock.diagonal_resolvent", "Fock.diagonal_slope",
    "Fock.entire_reciprocity_theorem", "Fock.equal_weight_sphere_lower", "Fock.equality_polynomial",
    "Fock.evaluation", "Fock.exists_unit", "Fock.extend_bijective",
    "Fock.factorial_lower", "Fock.finrank_ballSpace", "Fock.form_ae",
    "Fock.form_pos", "Fock.functional_gram", "Fock.functional_iso",
    "Fock.gamma_factor", "Fock.gamma_model", "Fock.gamma_scale",
    "Fock.gauss_exp", "Fock.gauss_join", "Fock.gauss_nonneg",
    "Fock.gauss_radius", "Fock.gauss_total", "Fock.gaussian_identity",
    "Fock.herm_diag", "Fock.herm_integral", "Fock.herm_join",
    "Fock.herm_self", "Fock.herm_smul_left", "Fock.herm_smul_right",
    "Fock.herm_star", "Fock.herm_sub", "Fock.herm_sub_right",
    "Fock.high_curvature_lower", "Fock.homogeneous", "Fock.homogeneous_bound",
    "Fock.integrable_exp_neg_abs", "Fock.integrable_prod_exp_neg_abs", "Fock.integral_density_scale",
    "Fock.integral_join", "Fock.integrated_value", "Fock.interior_Y",
    "Fock.inverse_identity", "Fock.inverse_real", "Fock.isolated_resolvent",
    "Fock.kernel_eval", "Fock.kernel_integrable", "Fock.kernel_integral",
    "Fock.kronecker_copies", "Fock.law_integral", "Fock.line_ae",
    "Fock.logGamma_analytic", "Fock.logMoment_eq", "Fock.log_affine",
    "Fock.log_smooth_all", "Fock.lower_equality", "Fock.lower_forces_rank",
    "Fock.marker_psd", "Fock.mass_exp", "Fock.mass_gram",
    "Fock.mass_isometry", "Fock.mass_left", "Fock.mass_log",
    "Fock.mass_pos", "Fock.mass_right", "Fock.mass_succ",
    "Fock.mass_zero_weight", "Fock.matching", "Fock.mellin_determinant_ennreal",
    "Fock.mellin_determinant_eq", "Fock.mellin_gamma_real", "Fock.mgf_mass",
    "Fock.mgf_ray", "Fock.midpoint", "Fock.mixed_const",
    "Fock.mixed_continuous", "Fock.mixed_diagonal", "Fock.mixed_gram",
    "Fock.mixed_integrable", "Fock.mixed_measurable", "Fock.mixed_nonneg",
    "Fock.mixed_pos", "Fock.mixed_rank_one", "Fock.moment_limit",
    "Fock.mon_word", "Fock.normalized_limit", "Fock.normalized_mass",
    "Fock.normalized_nat", "Fock.normalized_nonneg", "Fock.normalized_one",
    "Fock.normalized_pos", "Fock.normalized_zero", "Fock.not_integrable_of_not_rankDomain",
    "Fock.off_diagonal_integral", "Fock.origin", "Fock.origin_curvature",
    "Fock.orthogonal_moment", "Fock.pairing_self", "Fock.pairing_single",
    "Fock.polar_moment", "Fock.polar_ray_moment", "Fock.polar_separate",
    "Fock.posDef_det_eq_ofReal", "Fock.posDef_det_mono", "Fock.posDef_det_rank_one_update",
    "Fock.posDef_det_real_pos", "Fock.posDef_gaussian_integral", "Fock.posDef_gram_of_linIndep",
    "Fock.posDef_vecMulVec_psd", "Fock.positive_integral", "Fock.pow_sum_abs_mul_exp_bound",
    "Fock.power_evaluation", "Fock.powers", "Fock.product_integrable",
    "Fock.psd_sum", "Fock.radial_continuous", "Fock.radial_cs",
    "Fock.radial_exp", "Fock.radial_integrable", "Fock.radial_integral",
    "Fock.radial_interpolate", "Fock.radial_law", "Fock.radial_moments",
    "Fock.radial_nat", "Fock.radial_nonneg", "Fock.radial_product_integral",
    "Fock.radial_step", "Fock.radial_upper", "Fock.radius_exp",
    "Fock.radius_moment", "Fock.radius_rpow_moment", "Fock.rankDomain_exists_margin",
    "Fock.rankDomain_lt_one", "Fock.rankDomain_ray_iff", "Fock.rank_one_moment",
    "Fock.ratio_growth", "Fock.rayLog_div_limit", "Fock.rayLog_eq_log_Q_ray",
    "Fock.rayLog_neg_curvature", "Fock.rayProd_continuous", "Fock.rayProd_nonneg",
    "Fock.rayProd_scale", "Fock.ray_cgf", "Fock.ray_coeff",
    "Fock.ray_conclusion", "Fock.ray_constant", "Fock.ray_continuous",
    "Fock.ray_diagonal", "Fock.ray_gain_nonneg", "Fock.ray_integrable_iff",
    "Fock.ray_interior", "Fock.ray_lower", "Fock.ray_negative_theorem",
    "Fock.ray_pos", "Fock.ray_smooth", "Fock.ray_sphere_max",
    "Fock.ray_variance", "Fock.ray_weight_eq", "Fock.real_power",
    "Fock.real_super", "Fock.reciprocal_representation_theorem", "Fock.reflectAlong_inner",
    "Fock.removed_psd", "Fock.representing_general_psd", "Fock.representing_positive_real_moments",
    "Fock.resolved", "Fock.resolved_growth", "Fock.resolved_strict",
    "Fock.resolved_triangle", "Fock.rising_lower", "Fock.scalar_gamma",
    "Fock.scaled_radius", "Fock.separated", "Fock.shift_gamma",
    "Fock.shift_prod", "Fock.shift_sum", "Fock.shifted_gamma",
    "Fock.shifted_integrable", "Fock.single_integrable", "Fock.slope_bound",
    "Fock.small_rank_or_diagonal", "Fock.smooth_log", "Fock.spanRank_eq_card_of_posDef",
    "Fock.spanRank_eq_submatrix_rank", "Fock.spanRank_pos_of_nonempty", "Fock.spanRank_singleton_of_ne_zero",
    "Fock.sphere_lower", "Fock.sphere_max", "Fock.sphere_maximum_decay_theorem",
    "Fock.sphere_minimum_no_atom", "Fock.sphere_of_eq_powers", "Fock.sphere_of_power",
    "Fock.sphere_pos", "Fock.sphere_radius", "Fock.spherical_lc",
    "Fock.spherical_ratio", "Fock.split_pairing", "Fock.step_compare",
    "Fock.strict_log", "Fock.strong_sphere", "Fock.sum_pairs",
    "Fock.sym_norm", "Fock.sym_pair", "Fock.tStar_eq_one_of_posDef",
    "Fock.tStar_pos", "Fock.unified_curvature_theorem", "Fock.unified_ray_lower",
    "Fock.unified_ray_theorem", "Fock.unit_law", "Fock.unit_radius",
    "Fock.unit_step", "Fock.upper_growth", "Fock.value_exp",
    "Fock.value_expansion", "Fock.value_join", "Fock.values_bdd",
    "Fock.vanishing", "Fock.variance_convex", "Fock.volumeIoiPow_integral",
    "Fock.weighted_integrable", "Fock.weighted_integral", "Fock.weighted_off",
    "Fock.weighted_sphere_corollary", "Fock.weighted_sphere_lower", "Fock.weighted_sphere_upper",
    "Fock.weighted_step", "Fock.wick_gram", "Fock.wick_permanent",
    "Fock.wick_put", "Fock.word_permanent", "Fock.zero_case",
    "Fock.zero_form", "Forms.contraction", "Forms.curl",
    "Forms.curl_contraction", "Forms.dense_variance", "Forms.energy",
    "Forms.family_resolvent", "Forms.family_variance", "Forms.residual_test",
    "Forms.riesz", "Forms.symmetry", "Forms.variance_test",
    "Forms.weak_cost", "GammaAsymp.gamma_ratio_log_bound", "GammaAsymp.log_Gamma_mono",
    "GammaAsymp.log_Gamma_stirling_bounds", "GammaAsymp.log_stirlingSeq_bounds", "GammaAsymp.tendsto_log_Gamma_linear",
    "GammaAsymp.tendsto_log_Gamma_prefactor", "GammaAsymp.xlogx_sub_mono", "GammaAsymp.xlogx_sub_step",
    "GammaBlocks.convex_block", "GammaBlocks.convex_offset", "GammaBlocks.first_deriv",
    "GammaBlocks.normalize", "GammaBlocks.reciprocal_pair", "GammaBlocks.second_sum",
    "GammaBlocks.shift_deriv", "GammaBlocks.shift_pos", "GammaBlocks.term_deriv",
    "H1", "H2_log", "H2_scale",
    "L_floor", "L_strict", "L_test",
    "P_blocks", "P_cast", "P_diag",
    "P_pos", "Q_blocks", "Q_nonneg",
    "Q_one", "Q_pos", "Q_zero",
    "Radial.H_above", "Radial.H_anti", "Radial.H_below",
    "Radial.H_bounds", "Radial.H_cont", "Radial.H_deriv",
    "Radial.H_integral", "Radial.H_meas", "Radial.H_minorant",
    "Radial.H_tangent", "Radial.H_unit", "Radial.H_zero",
    "Radial.UnitBound.boundH", "Radial.UnitBound.boundK", "Radial.UnitBound.contH",
    "Radial.UnitBound.derivK", "Radial.UnitBound.intH", "Radial.UnitBound.intK",
    "Radial.UnitBound.int_mul", "Radial.UnitBound.meas", "Radial.UnitBound.smoothK",
    "Radial.ab_order", "Radial.abc_pos", "Radial.aval_decreasing",
    "Radial.aval_deriv", "Radial.aval_half", "Radial.aval_meas",
    "Radial.aval_smooth", "Radial.aval_threshold", "Radial.aw_integrable",
    "Radial.aw_pos", "Radial.barrier", "Radial.base_bounds",
    "Radial.base_deriv", "Radial.base_smooth", "Radial.beta_const",
    "Radial.beta_deriv", "Radial.beta_integral", "Radial.beta_log",
    "Radial.beta_meas", "Radial.beta_recurrence", "Radial.beta_shape",
    "Radial.beta_smooth", "Radial.bonusFor_eq_add", "Radial.bonusFor_meas",
    "Radial.bonusHigh_pos", "Radial.bonusUnif_pos", "Radial.bonus_meas",
    "Radial.bonus_pos", "Radial.bval_cont", "Radial.bval_meas",
    "Radial.bval_sq", "Radial.bval_tangent", "Radial.bw_eq",
    "Radial.bw_integrable", "Radial.cancel_gamma", "Radial.capR_one",
    "Radial.cap_bounds", "Radial.cap_correction", "Radial.cap_deriv",
    "Radial.cap_smooth", "Radial.chord", "Radial.coeff_limit",
    "Radial.coeff_pos", "Radial.cost_bounds", "Radial.cost_limits",
    "Radial.cost_meas", "Radial.cval_eq", "Radial.cval_lower",
    "Radial.cval_upper", "Radial.cw_integrable", "Radial.delta_pos",
    "Radial.derivative_bounds", "Radial.ell_bound", "Radial.ell_deriv",
    "Radial.ell_eq", "Radial.ell_meas", "Radial.ell_ode",
    "Radial.ell_shape", "Radial.ell_smooth", "Radial.ell_smooth_two",
    "Radial.endpoints", "Radial.envelope", "Radial.excess_bounds",
    "Radial.exp_max", "Radial.fee_meas", "Radial.flux_deriv",
    "Radial.flux_mass", "Radial.flux_one", "Radial.flux_zero",
    "Radial.gamma_gap", "Radial.gap_integral", "Radial.highCoeff_eq",
    "Radial.highCoeff_ge_kappaUnif", "Radial.highCoeff_pos", "Radial.hinge_deriv",
    "Radial.kappaUnif_pos", "Radial.kappa_pos", "Radial.kernel_bound",
    "Radial.kernel_deriv", "Radial.kernel_integrable", "Radial.kernel_meas",
    "Radial.kernel_pos", "Radial.kernel_root", "Radial.kernel_second",
    "Radial.kernel_unit", "Radial.lam_pos", "Radial.lam_sq",
    "Radial.logBound", "Radial.log_gap", "Radial.log_weight_norm",
    "Radial.loss_bound", "Radial.margin_high", "Radial.margin_low",
    "Radial.minorant_deriv", "Radial.mult_bounds", "Radial.mult_deriv",
    "Radial.mult_gradient", "Radial.mult_limit", "Radial.mult_loss",
    "Radial.mult_smooth", "Radial.mult_source", "Radial.pointwise_cost",
    "Radial.powBound", "Radial.price_bound", "Radial.price_le",
    "Radial.price_limit", "Radial.price_meas", "Radial.price_meas_d",
    "Radial.primitive_deriv", "Radial.primitive_zero", "Radial.quad_pos",
    "Radial.ramp_bounds", "Radial.ramp_deriv", "Radial.ramp_eq",
    "Radial.ramp_limit", "Radial.ramp_lower", "Radial.ramp_smooth",
    "Radial.ramp_zero", "Radial.rate_deriv", "Radial.rate_loss",
    "Radial.ratio_pos", "Radial.raw_margin_ge", "Radial.resolvent_subtract",
    "Radial.rho_lt", "Radial.rho_pos", "Radial.rho_sq_div_three_ge",
    "Radial.root_mass", "Radial.scale_floor", "Radial.shapePrimitive_cont",
    "Radial.shapePrimitive_deriv", "Radial.shape_bound", "Radial.shape_deriv",
    "Radial.shape_deriv_aux", "Radial.shape_eq", "Radial.shape_meas",
    "Radial.slack_pos", "Radial.small_radii", "Radial.smoothCost_deriv",
    "Radial.smooth_bounds", "Radial.smooth_of_deriv", "Radial.smooth_one",
    "Radial.soft_bounds", "Radial.soft_den", "Radial.soft_deriv",
    "Radial.soft_limit", "Radial.soft_smooth", "Radial.soft_zero",
    "Radial.square_energy", "Radial.square_source", "Radial.strict_margin",
    "Radial.strict_unified_margin", "Radial.tau_pos", "Radial.transK_meas",
    "Radial.unit_ae", "Radial.unit_pos", "Radial.weight_integrable",
    "Radial.weight_mass", "Radial.weight_pos", "Radial.weight_y",
    "Radial.weight_y2", "Radial.weight_y_int", "Radial.zeta_bound",
    "Radial.zeta_lt", "RankCases.all_gains", "RankCases.defect_nonneg",
    "RankCases.five_estimates", "RankCases.five_small", "RankCases.four_estimates",
    "RankCases.ordinary", "RankCases.pad_diag", "RankCases.pad_psd",
    "RankCases.power_trace", "RankCases.quartic", "RankCases.quartic_gain",
    "RankCases.quintic", "RankCases.ratio_steps", "RankCases.singular_gain",
    "RankCases.strict_sphere", "RankCases.strict_steps", "RankCases.to_four",
    "RankCases.unpad", "Resolvent.Frame.action", "Resolvent.Frame.basis_sq",
    "Resolvent.Frame.coeff_bound", "Resolvent.Frame.coord_inv", "Resolvent.Frame.cs",
    "Resolvent.Frame.d_eq", "Resolvent.Frame.diag_eq", "Resolvent.Frame.diagonalize",
    "Resolvent.Frame.expanded", "Resolvent.Frame.extract", "Resolvent.Frame.first_moment",
    "Resolvent.Frame.isometry", "Resolvent.Frame.k_eq", "Resolvent.Frame.left_radius",
    "Resolvent.Frame.lift_sq", "Resolvent.Frame.log_domination", "Resolvent.Frame.log_eq",
    "Resolvent.Frame.log_weight", "Resolvent.Frame.modes_deriv", "Resolvent.Frame.modes_norm",
    "Resolvent.Frame.modes_zero", "Resolvent.Frame.pair", "Resolvent.Frame.parseval",
    "Resolvent.Frame.part_integral", "Resolvent.Frame.phi_bounded", "Resolvent.Frame.phi_deriv",
    "Resolvent.Frame.phi_diff", "Resolvent.Frame.phi_zero", "Resolvent.Frame.point_image",
    "Resolvent.Frame.quadratic", "Resolvent.Frame.resolve", "Resolvent.Frame.right_product",
    "Resolvent.Frame.right_radius", "Resolvent.Frame.right_weight", "Resolvent.Frame.square_eq",
    "Resolvent.Frame.tangent_sum", "Resolvent.Frame.trace_eq", "Resolvent.Frame.undo",
    "Resolvent.Frame.vector_bound", "Resolvent.Frame.vector_deriv", "Resolvent.Frame.vector_zero",
    "Resolvent.Frame.zero_coeff", "Resolvent.T_cancel", "Resolvent.T_det",
    "Resolvent.T_expand", "Resolvent.T_pos", "Resolvent.T_solve",
    "Resolvent.absolute_log", "Resolvent.adjoint", "Resolvent.column",
    "Resolvent.decay", "Resolvent.diag_bound", "Resolvent.diag_real",
    "Resolvent.diffKernel_integral", "Resolvent.field_bound", "Resolvent.field_eq",
    "Resolvent.field_pair", "Resolvent.field_sq", "Resolvent.forward",
    "Resolvent.green_bound", "Resolvent.green_ratio", "Resolvent.green_slice_int",
    "Resolvent.green_slice_lower", "Resolvent.h_bound", "Resolvent.harmonic",
    "Resolvent.integrated_equation", "Resolvent.inverse_integral", "Resolvent.k_bound",
    "Resolvent.k_deriv", "Resolvent.k_sum", "Resolvent.kernel_deriv",
    "Resolvent.kernel_le", "Resolvent.kernel_nn", "Resolvent.meas_det",
    "Resolvent.meas_inverse", "Resolvent.product_radius", "Resolvent.q_eq",
    "Resolvent.radius_basis", "Resolvent.radius_one", "Resolvent.ratio_deriv",
    "Resolvent.ratio_lim", "Resolvent.rectangle", "Resolvent.scale_deriv",
    "Resolvent.scale_pos", "Resolvent.scaling", "Resolvent.slope_factor",
    "Resolvent.smooth_det", "Resolvent.smooth_inverse", "Resolvent.smooth_product",
    "Resolvent.strip_slope", "Resolvent.tangent", "Resolvent.trace_bound",
    "Resolvent.trace_ineq", "Resolvent.trace_uniform", "Resolvent.triangle_slope_factor",
    "Secant.linear_lower", "Secant.linear_strict", "Secant.monotone_step",
    "Secant.strict_of_midpoint", "Secant.strict_step", "Secant.upper",
    "SpecGate.lock_conditional_centering", "SpecGate.lock_fixed_positive_rays", "SpecGate.lock_negative_powers_and_inversion",
    "SpecGate.lock_origin_curvature_formula", "SpecGate.lock_pate_all_orders", "SpecGate.lock_quantitative_curvature",
    "SpecGate.lock_real_comparisons", "SpecGate.lock_real_log_convexity", "SpecGate.lock_reciprocal_representation",
    "SpecGate.lock_resolvent_slope", "SpecGate.lock_resolvent_slope_triangle", "SpecGate.lock_sphere_maximum_decay",
    "SpecGate.lock_unified_curvature", "SpecGate.lock_unified_fixed_positive_rays", "SpecGate.lock_weighted_sphere",
    "SpecGate.lock_yuan_parrilo", "Stoch.BoundedTest.nonneg", "Stoch.average_bound",
    "Stoch.average_tendsto", "Stoch.average_test", "Stoch.bounded_approx",
    "Stoch.far_origin", "Stoch.flux_deriv", "Stoch.flux_pos",
    "Stoch.mass", "Stoch.near_origin", "Stoch.shift_bound",
    "Stoch.sol_bound", "Stoch.sol_deriv", "Stoch.sol_eq",
    "Stoch.sol_meas", "Stoch.sol_nonneg", "Stoch.sol_pos",
    "Stoch.sol_smooth", "Stoch.sol_tendsto", "Stoch.source_bound",
    "Stoch.source_int", "Stoch.source_meas", "Stoch.source_zero",
    "Stoch.test_bound", "Stoch.test_int", "Stoch.test_strict",
    "Stoch.upper_flux", "Stoch.w_deriv", "Stoch.w_int",
    "Stoch.w_pos", "T9", "Tilt.Model.H_joint",
    "Tilt.Model.Hscore_cont", "Tilt.Model.Hscore_eq", "Tilt.Model.Hscore_ne",
    "Tilt.Model.K_bound", "Tilt.Model.K_deriv", "Tilt.Model.L2_A",
    "Tilt.Model.L2_Hscore", "Tilt.Model.L2_X", "Tilt.Model.L2_Y",
    "Tilt.Model.L2_centered", "Tilt.Model.L2_coord", "Tilt.Model.L2_drift",
    "Tilt.Model.L2_grad", "Tilt.Model.L2_inv", "Tilt.Model.L2_line",
    "Tilt.Model.L2_logline", "Tilt.Model.L2_score", "Tilt.Model.L2_u",
    "Tilt.Model.R_pos", "Tilt.Model.T_smooth", "Tilt.Model.Test.add",
    "Tilt.Model.Test.adjoint", "Tilt.Model.Test.adjoint_zero", "Tilt.Model.Test.db",
    "Tilt.Model.Test.global", "Tilt.Model.Test.lower", "Tilt.Model.Test.mem",
    "Tilt.Model.Test.mul", "Tilt.Model.Test.restrict", "Tilt.Model.V_inner",
    "Tilt.Model.V_norm", "Tilt.Model.W_L2", "Tilt.Model.W_smooth",
    "Tilt.Model.X_axis", "Tilt.Model.X_eq", "Tilt.Model.X_ne",
    "Tilt.Model.X_ne_iff", "Tilt.Model.Y_int", "Tilt.Model.Y_sum",
    "Tilt.Model.adjSum_energy", "Tilt.Model.adjSum_pair", "Tilt.Model.adj_support",
    "Tilt.Model.adj_wave", "Tilt.Model.adjoint_identity", "Tilt.Model.adjoint_pair",
    "Tilt.Model.ae", "Tilt.Model.ae_original", "Tilt.Model.aeν",
    "Tilt.Model.average_inverse", "Tilt.Model.balance", "Tilt.Model.bdd_int",
    "Tilt.Model.beta_integrable", "Tilt.Model.beta_stein", "Tilt.Model.bonusFor_int",
    "Tilt.Model.bonus_int", "Tilt.Model.bounded_dominance", "Tilt.Model.bump_cross",
    "Tilt.Model.bump_int", "Tilt.Model.bump_score", "Tilt.Model.bump_weight",
    "Tilt.Model.center_eq", "Tilt.Model.center_int", "Tilt.Model.center_log",
    "Tilt.Model.centeredU_eq", "Tilt.Model.centeredU_int", "Tilt.Model.centered_deriv",
    "Tilt.Model.centered_norm", "Tilt.Model.centered_pair", "Tilt.Model.centered_smooth",
    "Tilt.Model.circular_deficit", "Tilt.Model.circular_sign", "Tilt.Model.closable",
    "Tilt.Model.closed_pair", "Tilt.Model.coeff_first_int", "Tilt.Model.coeff_first_shift",
    "Tilt.Model.coeff_second_int", "Tilt.Model.coeff_second_shift", "Tilt.Model.commutator",
    "Tilt.Model.compact_cut", "Tilt.Model.compact_cut_mul", "Tilt.Model.compare_test",
    "Tilt.Model.contribution_bound", "Tilt.Model.contribution_eq", "Tilt.Model.coord_le",
    "Tilt.Model.core_dense", "Tilt.Model.core_dir", "Tilt.Model.core_mem",
    "Tilt.Model.cost_eq", "Tilt.Model.cost_int", "Tilt.Model.cost_integrable",
    "Tilt.Model.cost_measurable", "Tilt.Model.cost_transfer", "Tilt.Model.cross_centered_int",
    "Tilt.Model.cross_eq", "Tilt.Model.cross_int", "Tilt.Model.cut_eq",
    "Tilt.Model.cut_eventual", "Tilt.Model.cut_jet_limit", "Tilt.Model.cut_le",
    "Tilt.Model.cut_nn", "Tilt.Model.dW_eq", "Tilt.Model.dW_int",
    "Tilt.Model.d_inc", "Tilt.Model.d_smooth", "Tilt.Model.db_Y",
    "Tilt.Model.db_adj", "Tilt.Model.db_cut", "Tilt.Model.db_cut_bound",
    "Tilt.Model.db_cut_eventual", "Tilt.Model.db_den", "Tilt.Model.db_gauge",
    "Tilt.Model.db_gauge_bound", "Tilt.Model.db_logw", "Tilt.Model.db_radial",
    "Tilt.Model.db_sol", "Tilt.Model.db_sol_L2", "Tilt.Model.db_test",
    "Tilt.Model.db_u", "Tilt.Model.db_w", "Tilt.Model.defect_L2",
    "Tilt.Model.deficit_eq", "Tilt.Model.deficit_sign", "Tilt.Model.den_ge",
    "Tilt.Model.den_pos", "Tilt.Model.dens_bound", "Tilt.Model.dens_eq",
    "Tilt.Model.dens_int", "Tilt.Model.dense_form", "Tilt.Model.der_timesQ",
    "Tilt.Model.dh_eq", "Tilt.Model.difference_bound", "Tilt.Model.difference_green",
    "Tilt.Model.difference_log", "Tilt.Model.difference_ode", "Tilt.Model.difference_slope",
    "Tilt.Model.difference_triangle", "Tilt.Model.directional_equation", "Tilt.Model.div_re",
    "Tilt.Model.divergence", "Tilt.Model.dq_L2", "Tilt.Model.dq_eq",
    "Tilt.Model.dq_solve", "Tilt.Model.drift_along", "Tilt.Model.drift_pair",
    "Tilt.Model.drop_partner", "Tilt.Model.drop_score", "Tilt.Model.drop_weight",
    "Tilt.Model.dz_inv", "Tilt.Model.dz_jac", "Tilt.Model.dz_radial",
    "Tilt.Model.dz_wave", "Tilt.Model.energy_int", "Tilt.Model.ev_inc",
    "Tilt.Model.ev_norm_le", "Tilt.Model.expand_bonus", "Tilt.Model.expectation_beta",
    "Tilt.Model.factor_bonus", "Tilt.Model.factor_bonusFor", "Tilt.Model.factor_contribution",
    "Tilt.Model.factor_contributionFor", "Tilt.Model.factor_gain", "Tilt.Model.factor_gainFor",
    "Tilt.Model.fee_identity", "Tilt.Model.fee_integrable", "Tilt.Model.field_along",
    "Tilt.Model.field_coord", "Tilt.Model.field_dir", "Tilt.Model.flow_int",
    "Tilt.Model.flow_positive", "Tilt.Model.flow_strict", "Tilt.Model.flow_test",
    "Tilt.Model.form_equation", "Tilt.Model.full", "Tilt.Model.gap_cont",
    "Tilt.Model.gap_eq", "Tilt.Model.gap_explicit", "Tilt.Model.gap_sign",
    "Tilt.Model.gap_total", "Tilt.Model.gauge_bound", "Tilt.Model.gauge_cont",
    "Tilt.Model.gauge_pos", "Tilt.Model.gradQ_norm", "Tilt.Model.grad_axes",
    "Tilt.Model.grad_axis", "Tilt.Model.grad_pair", "Tilt.Model.gram_joint",
    "Tilt.Model.graph_add", "Tilt.Model.graph_limit", "Tilt.Model.graph_mul",
    "Tilt.Model.h_bdd", "Tilt.Model.h_smooth", "Tilt.Model.ibp",
    "Tilt.Model.ibp_cut", "Tilt.Model.int_u_inv", "Tilt.Model.integrable",
    "Tilt.Model.integral", "Tilt.Model.integral_dens", "Tilt.Model.integralν",
    "Tilt.Model.intν", "Tilt.Model.invU_int", "Tilt.Model.inv_bdd",
    "Tilt.Model.inv_bound", "Tilt.Model.inv_joint", "Tilt.Model.inv_smooth",
    "Tilt.Model.inv_sol", "Tilt.Model.isOpen", "Tilt.Model.j_inc",
    "Tilt.Model.jac_L2", "Tilt.Model.jac_apply", "Tilt.Model.jac_diag",
    "Tilt.Model.jac_grad", "Tilt.Model.jac_hol", "Tilt.Model.jac_meas",
    "Tilt.Model.jac_original", "Tilt.Model.jac_self", "Tilt.Model.jac_smooth",
    "Tilt.Model.jac_vec", "Tilt.Model.joint_int", "Tilt.Model.joint_meas",
    "Tilt.Model.k_int", "Tilt.Model.len_ne", "Tilt.Model.len_pos",
    "Tilt.Model.len_sq", "Tilt.Model.limiting_cost", "Tilt.Model.linear_integrable",
    "Tilt.Model.local_price", "Tilt.Model.log_L2", "Tilt.Model.log_int",
    "Tilt.Model.log_slope", "Tilt.Model.mass", "Tilt.Model.mass_pos",
    "Tilt.Model.matrix_equation", "Tilt.Model.mean_cont", "Tilt.Model.meas_flow",
    "Tilt.Model.meas_on", "Tilt.Model.mixed_exp", "Tilt.Model.moment_slope",
    "Tilt.Model.no_score", "Tilt.Model.other_L2", "Tilt.Model.outlay_int",
    "Tilt.Model.outlay_lim", "Tilt.Model.outlay_meas", "Tilt.Model.pair_eq",
    "Tilt.Model.pair_int", "Tilt.Model.poly_majorant", "Tilt.Model.potential_hol",
    "Tilt.Model.product_jac", "Tilt.Model.q_smooth", "Tilt.Model.r_real",
    "Tilt.Model.r_sq", "Tilt.Model.radial_first", "Tilt.Model.radial_ibp",
    "Tilt.Model.radial_ibp_first", "Tilt.Model.radial_ibp_second", "Tilt.Model.radial_law_first",
    "Tilt.Model.radial_law_second", "Tilt.Model.radial_second", "Tilt.Model.radial_sign",
    "Tilt.Model.radial_strict", "Tilt.Model.radius_int", "Tilt.Model.radius_nn",
    "Tilt.Model.ray_floor", "Tilt.Model.ray_floorFor", "Tilt.Model.ray_rescale",
    "Tilt.Model.rdot_int", "Tilt.Model.reference_deriv", "Tilt.Model.reference_equation",
    "Tilt.Model.reference_log", "Tilt.Model.regular_graph", "Tilt.Model.remainder_nn",
    "Tilt.Model.rescaled_bound", "Tilt.Model.rescaled_boundFor", "Tilt.Model.residual_cost",
    "Tilt.Model.residual_equation", "Tilt.Model.residual_pair", "Tilt.Model.restore_mass",
    "Tilt.Model.revenue_int", "Tilt.Model.revenue_pair", "Tilt.Model.same_ae",
    "Tilt.Model.scalar_equation", "Tilt.Model.scaled_log", "Tilt.Model.score_hol",
    "Tilt.Model.score_sq", "Tilt.Model.score_square", "Tilt.Model.shape_int",
    "Tilt.Model.slope_estimate", "Tilt.Model.slope_strict", "Tilt.Model.slope_triangle",
    "Tilt.Model.smooth_Hscore", "Tilt.Model.smooth_Y", "Tilt.Model.smooth_cut",
    "Tilt.Model.smooth_cut_mul", "Tilt.Model.smooth_den", "Tilt.Model.smooth_drift",
    "Tilt.Model.smooth_gauge", "Tilt.Model.smooth_logw", "Tilt.Model.smooth_score",
    "Tilt.Model.smooth_u", "Tilt.Model.smooth_w", "Tilt.Model.smooth_χ",
    "Tilt.Model.sol_L2", "Tilt.Model.sol_bound", "Tilt.Model.sol_smooth",
    "Tilt.Model.sol_split", "Tilt.Model.solution_eq", "Tilt.Model.split_field",
    "Tilt.Model.squareH_int", "Tilt.Model.squareMean_cont", "Tilt.Model.squareMean_int",
    "Tilt.Model.squareMean_scalar", "Tilt.Model.squareMean_sign", "Tilt.Model.squareν",
    "Tilt.Model.stein_continuous", "Tilt.Model.stein_identity", "Tilt.Model.stochastic_dominance",
    "Tilt.Model.support_cut", "Tilt.Model.support_cut_le", "Tilt.Model.testK",
    "Tilt.Model.test_L2", "Tilt.Model.test_cross", "Tilt.Model.test_cross_int",
    "Tilt.Model.test_cut", "Tilt.Model.test_linear", "Tilt.Model.test_meas",
    "Tilt.Model.test_pair", "Tilt.Model.test_smooth", "Tilt.Model.test_total",
    "Tilt.Model.test_zero", "Tilt.Model.tilted_bound", "Tilt.Model.tilted_boundFor",
    "Tilt.Model.timesQ_bound", "Tilt.Model.timesQ_eq", "Tilt.Model.totalU_bound",
    "Tilt.Model.totalU_deriv", "Tilt.Model.trace_int", "Tilt.Model.transK_L2",
    "Tilt.Model.transfer", "Tilt.Model.u_cast", "Tilt.Model.u_eq",
    "Tilt.Model.u_meas", "Tilt.Model.u_pos", "Tilt.Model.unit",
    "Tilt.Model.unit_norm", "Tilt.Model.value_ne", "Tilt.Model.variance",
    "Tilt.Model.volume_ac", "Tilt.Model.w_cont", "Tilt.Model.w_exp",
    "Tilt.Model.w_nn", "Tilt.Model.w_zero", "Tilt.Model.wave_lp",
    "Tilt.Model.wave_norm", "Tilt.Model.wave_smooth", "Tilt.Model.weightQ_smooth",
    "Tilt.Model.weight_const", "Tilt.Model.ν_sign", "Tilt.TestsPositive.extend",
    "Tilt.TestsPositive.strict", "Tilt.asL2_add", "Tilt.asL2_ae",
    "Tilt.asL2_eq", "Tilt.asL2_limit", "Tilt.asL2_mul",
    "Tilt.asL2_sub", "Tilt.asL2_sum", "Tilt.axis_herm",
    "Tilt.axis_sum", "Tilt.d_db", "Tilt.d_dz",
    "Tilt.d_partial", "Tilt.db_add", "Tilt.db_axes",
    "Tilt.db_chain", "Tilt.db_congr", "Tilt.db_conj",
    "Tilt.db_const", "Tilt.db_const_mul", "Tilt.db_direction",
    "Tilt.db_dz", "Tilt.db_holo", "Tilt.db_line",
    "Tilt.db_mul", "Tilt.db_radius", "Tilt.db_sq",
    "Tilt.db_sub", "Tilt.db_sum", "Tilt.diff_cast",
    "Tilt.diff_conj", "Tilt.dz_congr", "Tilt.dz_conj",
    "Tilt.dz_const", "Tilt.dz_const_mul", "Tilt.dz_holo",
    "Tilt.dz_mul", "Tilt.dz_sub", "Tilt.dz_sum",
    "Tilt.energy_coord", "Tilt.energy_mul_bound", "Tilt.fderiv_line",
    "Tilt.herm_axis", "Tilt.hol", "Tilt.inner_as",
    "Tilt.integral_db", "Tilt.integral_partial", "Tilt.norm_as",
    "Tilt.point_price", "Tilt.rdot_abs", "Tilt.rdot_add",
    "Tilt.rdot_scale", "Tilt.rdot_self", "Tilt.re_as",
    "Tilt.real_linear", "Tilt.scalar_cross", "Tilt.scalar_int",
    "Tilt.scalar_mass", "Tilt.scalar_mean", "Tilt.scalar_u",
    "Tilt.smooth_cast", "Tilt.smooth_conj", "Tilt.smooth_db",
    "Tilt.smooth_dz", "Tilt.smooth_line", "Tilt.support_db",
    "Tilt.tail_primitive", "Tilt.weighted_energy", "WeakRadial.Law.apply_profile",
    "WeakRadial.Law.extend", "WeakRadial.Law.primitive", "WeakRadial.Law.truncated",
    "WeakRadial.Profile.meas_trim", "WeakRadial.Profile.stop_eq", "WeakRadial.Profile.stopped_bound",
    "WeakRadial.Profile.trim_bound", "WeakRadial.approx_cut", "WeakRadial.compact_size",
    "WeakRadial.growth_profile", "WeakRadial.inside", "WeakRadial.lo_hi",
    "WeakRadial.lo_one", "WeakRadial.lo_pos", "WeakRadial.pass_limit",
    "WeakRadial.pass_pair", "WeakRadial.primitive_bounds", "WeakRadial.profile_int",
    "WeakRadial.rearrange", "WeakRadial.scaled_ftc", "WeakRadial.scaled_profile",
    "Wirtinger.adj_Z", "Wirtinger.adj_db", "Wirtinger.adj_dz",
    "Wirtinger.adjoint", "Wirtinger.anti_adjoint", "Wirtinger.anti_derivative",
    "Wirtinger.anti_radial", "Wirtinger.avg_add", "Wirtinger.avg_monomial",
    "Wirtinger.avg_sub", "Wirtinger.coeff_euler", "Wirtinger.differentiate_number",
    "Wirtinger.energy", "Wirtinger.energy_bound", "Wirtinger.energy_power",
    "Wirtinger.ev_adj", "Wirtinger.grade_X", "Wirtinger.grade_free",
    "Wirtinger.grade_mul", "Wirtinger.grade_one", "Wirtinger.grade_pow",
    "Wirtinger.grade_prod", "Wirtinger.grade_sum", "Wirtinger.grade_zero",
    "Wirtinger.holo_radial", "Wirtinger.ibp", "Wirtinger.integrable",
    "Wirtinger.lap_power", "Wirtinger.lap_radial", "Wirtinger.mixed_pair",
    "Wirtinger.mon_density", "Wirtinger.number_symm", "Wirtinger.pair_add",
    "Wirtinger.pair_const", "Wirtinger.pair_integral", "Wirtinger.pair_nat",
    "Wirtinger.pair_pos", "Wirtinger.pair_self", "Wirtinger.pair_sub",
    "Wirtinger.pair_sum", "Wirtinger.pair_symm", "Wirtinger.pair_zero",
    "Wirtinger.power_pair", "Wirtinger.pure_energy", "Wirtinger.radial_db",
    "Wirtinger.radial_dz", "Wirtinger.radial_eval", "Wirtinger.radius_pair",
    "Wirtinger.split_anti", "Wirtinger.split_eval", "Wirtinger.split_holo",
    "Wirtinger.tangential", "Wirtinger.trace_arithmetic", "Wirtinger.trace_cs",
    "Wirtinger.trace_lap", "Wirtinger.trace_sub", "Wirtinger.trace_symm",
    "Z_eq", "Z_nonneg", "Z_pos",
    "Z_tensor", "all_ratio_bounds", "bFactor_eq",
    "bFactor_floor", "bFactor_mono", "bFactor_pos",
    "bFactor_strict", "brualdi", "cap_pos",
    "centered_psd", "comparison_reduction", "convex_from_curvature",
    "convex_from_ray", "copies_psd", "corrected_mono",
    "corrected_ratio", "diagonal_copies", "diagonal_equality",
    "diagonal_real", "diagonal_tensor", "diagonal_tensors_iff",
    "direct_sum_sphere", "first_center_all", "first_center_eq",
    "gain_power", "gain_sphere", "gradient_isotropic",
    "gram_factor", "gram_vectors", "hk_of_square",
    "log_convex_consequences", "low_rank_power", "low_rank_ratios",
    "marcus", "marcus_strict", "matrix_stopping",
    "minimal_gram", "mono_star", "mono_transport",
    "nonzero_diag", "norm_square", "normalize_lc",
    "of_gram", "orbit_column", "orbit_mono_psd",
    "orbit_row", "orbit_sum_nonneg", "pate_from_log",
    "per_transport", "perm_eq_sum", "permanent_blocks",
    "permanent_im_eq_zero", "permanent_nonneg", "permanent_re_nonneg",
    "positive_or_zero", "power_of_ratio", "powers_blocks",
    "principal_empty", "principal_insert", "principal_pair",
    "principal_step", "principal_univ", "psd_star",
    "q_div", "q_second", "quintic_base",
    "radialFactor_pos", "radialFactor_ratio", "radialFactor_root",
    "radialRatio_mono", "radialRatio_product", "rank_four_from_seven",
    "rank_four_from_six", "rank_gain", "rank_one_F",
    "rank_one_P", "rank_one_factorial", "rank_one_factors",
    "rank_one_prod", "rank_one_ratio", "rank_one_tensor",
    "rank_positive", "real_from_log", "real_mul_re",
    "real_weights", "rectangular", "reflected_pair",
    "represent_log", "risingStep_pos", "rising_lower_rank",
    "root_of_ratios", "root_ratio_ceiling", "scale_correlation",
    "second_floor", "second_moment", "second_ratio",
    "second_test", "separate_bound", "sharp_lc",
    "sharp_ratios", "shuffle_injective", "shuffle_mono",
    "singular_strict", "sphere_from_log", "stopping_test",
    "strict_pair", "sum_copies", "supermultiplicative_of_log_convex",
    "tensor_moment_test", "tensor_of_power", "tensor_positive",
    "tensor_swap", "threshold_eq", "zero_diagonal",
)
GATES = PAPER + COMPONENTS
MAIN_TARGETS = ([PACKAGE + "." + x for x in COMPONENTS + AUXILIARY] +
                [AUDIT + ".spec_gate_" + x for x in GATES] + [AUDIT + ".verified_bundle"])
OLD_SYNTAX = re.compile(r"\b(?:if_pos|if_neg|dif_pos|dif_neg|push_neg|letI)\b|[∑∏][^,\n]*\bin\b")


def without_comments(body):
    return "\n".join(x.split("--", 1)[0] for x in body.splitlines())


def balanced(code, filename):
    pairs = {")": "(", "]": "[", "}": "{", "⟩": "⟨"}
    stack = []
    for lineno, line in enumerate(code.splitlines(), 1):
        for c in line:
            if c in pairs.values():
                stack.append((c, lineno))
            if c in pairs:
                require(stack and stack[-1][0] == pairs[c],
                        f"{filename}:{lineno}: mismatched {c}, stack={stack[-3:]}")
                stack.pop()
    require(not stack, f"{filename}: unclosed delimiters {stack[-3:]}")


def audit_propositions(specs, main, audit_text):
    require("public import Mathlib" in specs and PACKAGE + "." not in
            specs.replace(PACKAGE + ".SpecGate", ""), "Specs must be stand-alone Mathlib expressions")
    statements = re.findall(r"^def (\w+) : Prop :=\n(.*?)(?=\n\n)", specs, re.M | re.S)
    require(Counter(n for n,_ in statements) == Counter(GATES), "Unexpected or missing specs")
    gate_pattern = (r"^theorem spec_gate_(\w+) :\s+SpecGate\.\1 =\s+"
                    r"\(\n(.*?)\) := rfl$")
    gates = re.findall(gate_pattern, audit_text, re.M | re.S)
    require(Counter(n for n,_ in gates) == Counter(GATES), "Expected literal rfl gates")
    text = dict(statements)
    for name, rhs in gates:
        require("SpecGate." not in rhs and PACKAGE + "." not in rhs,
                "Non-native gate for " + name)
        require(" ".join(rhs.split()) == " ".join(text[name].split()), "Gate mismatch for " + name)
    require(sha256(ROOT / PACKAGE / "SpecGates.lean") == "e151d5c71073fb9768ffe8d7ea1858a1d2fe93337e7ffe92374d75e23b30a938",
            "Native proposition inventory differs from the reviewed statements")
    proofs = re.findall(r"^theorem (\w+) : SpecGate\.\1 :=", main, re.M)
    require(set(COMPONENTS) <= set(proofs), "Missing proof declarations: " +
            str(set(COMPONENTS)-set(proofs)))
    bundle = audit_text.split("theorem verified_bundle :", 1)[1].split("end "+AUDIT, 1)[0]
    require(Counter(re.findall(r"SpecGate\.(\w+)", bundle)) == Counter(proofs),
            "Bundle type differs from Main declarations")
    require(Counter(re.findall(PACKAGE+r"\.(\w+)", bundle)) == Counter(proofs),
            "Bundle proof differs from Main declarations")
    require(set(proofs) <= set(GATES), "Unregistered proof in bundle")
    missing = [x for x in PAPER if x not in proofs]
    return missing


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        input=stdin,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def source_theorems(files):
    declarations = {}
    for path in files:
        scopes = []
        for line in without_comments(path.read_text(encoding="utf-8")).splitlines():
            scope = re.match(r"^(namespace|section|noncomputable section)(?: ([.\w]+))?$", line)
            if scope:
                scopes.append((scope[1], scope[2]))
            elif re.fullmatch(r"end(?: [\w.]+)?", line):
                require(scopes, f"Unmatched end in {path.name}")
                _, name = scopes.pop()
                require(line == ("end " + name if name else "end"), f"Mismatched end in {path.name}")
            elif match := re.match(r"^(?:@\[simp\] )?theorem ([.\w']+)", line):
                prefix = [name for kind, name in scopes if kind == "namespace"]
                name = ".".join(prefix + [match[1]])
                require(name not in declarations, f"Duplicate declaration {name}")
                declarations[name] = path
        require(not scopes, f"Unclosed scopes in {path.name}")
    return declarations


def source_audit():
    files = sorted(
        p
        for p in ROOT.rglob("*.lean")
        if not {".lake", ".git", "_refs"}.intersection(p.relative_to(ROOT).parts)
    )
    require(files, "No .lean files found")
    counts, digests, findings = {}, {}, []
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        counts[name] = len(lines)
        digests[name] = sha256(path)
        for number, line in enumerate(lines, 1):
            code_part = line
            if FORBIDDEN.search(line) or OLD_SYNTAX.search(code_part.split("--", 1)[0]):
                findings.append(f"{name}:{number}: {line.strip()}")
    require(not findings, "\n".join(findings))
    require(
        (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
        "Unexpected Lean toolchain pin",
    )
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = PRINT.findall(audit_text)
    rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"
    config = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    require(f'rev = "{rev}"' in config and f'name = "{PACKAGE}"' in config, "Package or revision mismatch")
    require('name = "pate_all_orders"' in config and '[[lean_lib]]' in config, "Package name")
    for flag in ("autoImplicit", "relaxedAutoImplicit"):
        require(re.search(r"^" + flag + r"\s*=\s*false\s*$", config, re.M), "Incorrect " + flag)
    manifest = ROOT / "lake-manifest.json"
    require(sha256(manifest) == "2d3ee2fccfad378b3904e24a8e0a9fd10880c779da47ced7d5a50b379aacaf31", "Reference manifest differs")
    package = ROOT / PACKAGE
    for path in files:
        body = path.read_text(encoding="utf-8")
        require(re.match(r"module\n\n(?:public import [\w.]+\n)+\n@\[expose\] public section\n", body),
                f"Wrong module header in {path}")
        code = without_comments(body)
        require(not re.search(r"^\s*import\s", code, re.M), f"Hidden import in {path}")
        balanced(code, path.name)
    require((ROOT / (PACKAGE + ".lean")).read_text().splitlines()[2] == "public import " + AUDIT,
            "Root module must import Audit")
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace(os.sep, "."): p for p in files}
    visited = set()
    def visit(name, ancestors):
        require(name in modules, f"Unresolved import {name}")
        require(name not in ancestors, f"Cycle of imports through {name}")
        if name in visited:
            return
        body = modules[name].read_text(encoding="utf-8")
        for mod in re.findall(r"^public import (\S+)$", body, re.MULTILINE):
            if mod != "Mathlib" and not mod.startswith("Mathlib."):
                visit(mod, ancestors | {name})
        visited.add(name)
    visit(PACKAGE, set())
    require(visited == set(modules), f"Unreachable source modules: {set(modules)-visited}")
    specs = (package / "SpecGates.lean").read_text(encoding="utf-8")
    main = (package / "Main.lean").read_text(encoding="utf-8")
    missing = audit_propositions(specs, main, audit_text)
    targets = MAIN_TARGETS + [PACKAGE + "." + x for x in PAPER if x not in missing]
    require(Counter(explicit) == Counter(targets),
            f"Audit targets differ: {set(explicit) ^ set(targets)}")
    declarations = source_theorems(files)
    require(set(explicit) == set(declarations), "Full theorem audit is missing " + str(sorted(set(declarations)-set(explicit))))
    absent = sorted(set(explicit) - declarations.keys())
    require(not absent, f"Printed theorem names missing in source: {absent}")
    return {
        "theorem_declarations": len(declarations),
        "component_proofs": len(COMPONENTS),
        "native_rfl_source_gates": len(GATES),
        "unproved_paper_statements": missing,
        "acyclic_reachable_modules": len(visited),
        "static_targets": len(explicit),
        "mathlib_revision": rev,
        "file_count": len(files),
        "total_lines": sum(counts.values()),
        "per_file_lines": counts,
        "source_sha256": digests,
        "forbidden_constructs": 0,
    }


def check_axioms(lake, env):
    lean = [lake, "env", "lean", "--stdin"]
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = sorted(set(PRINT.findall(audit_text)))
    for req in MAIN_TARGETS:
        require(req in explicit, f"Missing #print axioms for {req} in Audit.lean")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in explicit)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(explicit) == set(found), f"Axiom output mismatch: missing={set(explicit)-set(found)}")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return explicit, found, output


def inspect_export(path: Path, targets: set[str]):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"), f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(
                        kind == "thm" and "type" in decl and "value" in decl,
                        f"{name} is missing an exported theorem type or proof",
                    )
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {
        "lean_version": VERSION,
        "lean_githash": meta["lean"]["githash"],
        "exporter": meta["exporter"],
        "format": meta["format"],
        "bytes": path.stat().st_size,
        "lines": lines,
        "sha256": digest.hexdigest(),
        "axioms": sorted(assumptions),
        "targets": sorted(found),
        "decl_counts": dict(counts),
        "total_exported_decls": sum(counts.values()),
    }


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-complete", action="store_true",
                        help="Fail if any of the manuscript statements lacks a proof declaration.")
    parser.add_argument("--static-only", action="store_true", help="Run only static source hygiene checks.")
    parser.add_argument("--fresh", action="store_true", help="Also recheck Audit from scratch with leanchecker --fresh.")
    parser.add_argument("--threads", type=int, default=4, help="Rust nanoda_bin checker threads.")
    parser.add_argument("--json-out", type=Path, default=ROOT / "lean_audit_report.json")
    parser.add_argument("--nanoda-out", type=Path, default=ROOT / "nanoda_report.txt")
    parser.add_argument("--axioms-out", type=Path, default=ROOT / "axioms_report.txt")
    parser.add_argument("--archive", type=Path, help="Optionally retain the replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()

    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.", flush=True)
    print(f"Import DAG: {report['acyclic_reachable_modules']} reachable modules, acyclic. "
          f"Literal Mathlib rfl gates: {report['native_rfl_source_gates']} source matches.")
    if report["unproved_paper_statements"]:
        print("INCOMPLETE. Specification only: " + ", ".join(report["unproved_paper_statements"]))
    print(f"Source declarations: {report['theorem_declarations']} theorems, "
          f"{report['component_proofs']} component proofs. "
          f"Paper proofs: {len(PAPER) - len(report['unproved_paper_statements'])}/{len(PAPER)}.")
    if args.require_complete and report["unproved_paper_statements"]:
        raise SystemExit("Full paper proof bundle is absent.")
    if args.static_only:
        print(f"Forbidden constructs: {report['forbidden_constructs']}. Lean v{VERSION}, "
              f"Mathlib {report['mathlib_revision'][:8]}, manifest and {report['static_targets']} print targets checked.")
        print("Source checks only. Elaboration, warnings, proof dependencies and kernel replay are untested.")
        return

    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(args.threads)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    t = time.monotonic()
    checked([lake, "--wfail", "build", PACKAGE], env)
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    targets, axioms, axioms_text = check_axioms(lake, env)
    args.axioms_out.write_text(axioms_text, encoding="utf-8")
    report.update(axioms=axioms, explicit_audit_targets=targets)
    print(f"Build and theorem axiom checks passed for {len(targets)} audit targets.", flush=True)

    with tempfile.TemporaryDirectory(prefix="pate-audit-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run(
                [lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                cwd=ROOT,
                env=env,
                stdout=out,
                check=True,
            )
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(
            f"Checked proof export {report['export']['sha256']} ({report['export']['total_exported_decls']} decls).",
            flush=True,
        )
        for binary in ("leanchecker", "leanchecker-paranoid"):
            report[binary + "_from_export"] = replay(
                binary + " --from-export",
                [bins[binary], "--from-export", str(export)],
                env,
            )
            replay_data = report[binary + "_from_export"]
            KERNEL_REPORTS[binary].write_text(
                f"{PACKAGE} {binary} --from-export\n"
                f"Lean v{VERSION}\nExport SHA-256: {report['export']['sha256']}\n"
                f"Exit code: {replay_data['exit_code']}\nSeconds: {replay_data['seconds']}\n"
                f"{replay_data['output']}\n", encoding="utf-8")
        if args.fresh:
            report["leanchecker_fresh"] = replay(
                "lake env leanchecker --fresh " + AUDIT,
                [lake, "env", "leanchecker", "--fresh", AUDIT],
                env,
            )
        config = Path(tmp) / "nanoda.json"
        config.write_text(
            json.dumps(
                {
                    "export_file_path": str(export),
                    "permitted_axioms": sorted(ALLOWED),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_to_stdout": True,
                    "print_success_message": True,
                    "num_threads": args.threads,
                }
            )
        )
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(
            count == report["export"]["total_exported_decls"],
            f"Rust declaration count {count} disagrees with NDJSON inventory {report['export']['total_exported_decls']}",
        )
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        args.nanoda_out.write_text(
            f"{PACKAGE} Quadruple-Kernel & nanoda_bin Verification Report\n"
            f"=============================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"Exported targets: {', '.join(targets)}\n"
            f"Exported axioms: {', '.join(report['export']['axioms'])}\n"
            f"Total exported declarations: {count}\n"
            f"leanchecker --from-export: PASS ({report['leanchecker_from_export']['seconds']}s)\n"
            f"leanchecker-paranoid --from-export: PASS ({report['leanchecker-paranoid_from_export']['seconds']}s)\n"
            f"nanoda_bin: PASS ({nanoda['seconds']}s) — {nanoda['output']}\n",
            encoding="utf-8",
        )
        if args.archive:
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)

    report["elapsed_seconds"] = elapsed(started)
    args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Replay of the listed targets passed. Rust checked {count} declarations with zero errors.", flush=True)
    if report["unproved_paper_statements"]:
        raise SystemExit("INCOMPLETE. This replay covers components only. Missing paper proofs: "
                         + ", ".join(report["unproved_paper_statements"]))


if __name__ == "__main__":
    main()
