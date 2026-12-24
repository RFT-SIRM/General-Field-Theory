// Lean compiler output
// Module: GeneralFieldTheory.Model
// Imports: public import Init public meta import Init public import EvgenyTheorem public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_modeCount(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_modeCount___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_modeCount(lean_object* v_m_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_2_ = lean_unsigned_to_nat(3u);
v___x_3_ = lean_unsigned_to_nat(1u);
v___x_4_ = lean_nat_add(v_m_1_, v___x_3_);
v___x_5_ = lean_nat_pow(v___x_2_, v___x_4_);
lean_dec(v___x_4_);
v___x_6_ = lean_nat_add(v___x_5_, v___x_2_);
lean_dec(v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_modeCount___boxed(lean_object* v_m_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = lp_GeneralFieldTheory_GeneralFieldTheory_modeCount(v_m_7_);
lean_dec(v_m_7_);
return v_res_8_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Algebra_BigOperators_Group_Finset_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_Model(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Algebra_BigOperators_Group_Finset_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
