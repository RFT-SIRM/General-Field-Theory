// Lean compiler output
// Module: GeneralFieldTheory.ConcreteMoments
// Imports: public import Init public meta import Init public import EvgenyTheorem.PointModel2 public import EvgenyTheorem.OrientSq public import EvgenyTheorem.CornerLocality public import GeneralFieldTheory.BlockFlattening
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
lean_object* lp_EvgenyTheorem_EvgenyTheorem_vIdx(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lp_EvgenyTheorem_EvgenyTheorem_pdeg(lean_object*, lean_object*);
lean_object* lp_EvgenyTheorem_Nat_cast___at___00EvgenyTheorem_HC12_spec__0(lean_object*);
LEAN_EXPORT uint8_t lp_GeneralFieldTheory_GeneralFieldTheory_levelOrientationDecidableRel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_levelOrientationDecidableRel___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_pointBlockDegree(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_GeneralFieldTheory_GeneralFieldTheory_levelOrientationDecidableRel(lean_object* v_m_1_, lean_object* v_p_2_, lean_object* v_q_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; uint8_t v___x_6_; 
v___x_4_ = lp_EvgenyTheorem_EvgenyTheorem_vIdx(v_m_1_, v_p_2_);
v___x_5_ = lp_EvgenyTheorem_EvgenyTheorem_vIdx(v_m_1_, v_q_3_);
v___x_6_ = lean_nat_dec_le(v___x_4_, v___x_5_);
lean_dec(v___x_5_);
lean_dec(v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_levelOrientationDecidableRel___boxed(lean_object* v_m_7_, lean_object* v_p_8_, lean_object* v_q_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = lp_GeneralFieldTheory_GeneralFieldTheory_levelOrientationDecidableRel(v_m_7_, v_p_8_, v_q_9_);
lean_dec_ref(v_q_9_);
lean_dec_ref(v_p_8_);
lean_dec(v_m_7_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_pointBlockDegree(lean_object* v_m_12_, lean_object* v_p_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = lp_EvgenyTheorem_EvgenyTheorem_pdeg(v_m_12_, v_p_13_);
v___x_15_ = lp_EvgenyTheorem_Nat_cast___at___00EvgenyTheorem_HC12_spec__0(v___x_14_);
return v___x_15_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem_PointModel2(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem_OrientSq(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem_CornerLocality(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_BlockFlattening(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteMoments(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem_PointModel2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem_OrientSq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem_CornerLocality(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_BlockFlattening(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
