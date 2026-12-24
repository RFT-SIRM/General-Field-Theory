// Lean compiler output
// Module: GeneralFieldTheory.ConcreteThirdMoment
// Imports: public import Init public meta import Init public import GeneralFieldTheory.ConcreteMoments public import GeneralFieldTheory.ThirdMoments public import GeneralFieldTheory.GasketTriangleGeometry public import EvgenyTheorem.PairUnit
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_sortedPointEdge(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_sortedPointEdge(lean_object* v_p_1_, lean_object* v_q_2_){
_start:
{
uint8_t v___y_4_; lean_object* v_fst_7_; lean_object* v_snd_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; uint8_t v___x_11_; 
v_fst_7_ = lean_ctor_get(v_p_1_, 0);
v_snd_8_ = lean_ctor_get(v_p_1_, 1);
v_fst_9_ = lean_ctor_get(v_q_2_, 0);
v_snd_10_ = lean_ctor_get(v_q_2_, 1);
v___x_11_ = lean_nat_dec_le(v_fst_7_, v_fst_9_);
if (v___x_11_ == 0)
{
v___y_4_ = v___x_11_;
goto v___jp_3_;
}
else
{
uint8_t v___x_12_; 
v___x_12_ = lean_nat_dec_le(v_snd_8_, v_snd_10_);
v___y_4_ = v___x_12_;
goto v___jp_3_;
}
v___jp_3_:
{
if (v___y_4_ == 0)
{
lean_object* v___x_5_; 
v___x_5_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5_, 0, v_q_2_);
lean_ctor_set(v___x_5_, 1, v_p_1_);
return v___x_5_;
}
else
{
lean_object* v___x_6_; 
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v_p_1_);
lean_ctor_set(v___x_6_, 1, v_q_2_);
return v___x_6_;
}
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteMoments(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ThirdMoments(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GasketTriangleGeometry(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem_PairUnit(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteThirdMoment(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteMoments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ThirdMoments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GasketTriangleGeometry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem_PairUnit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
