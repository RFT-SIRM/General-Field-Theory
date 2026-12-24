// Lean compiler output
// Module: GeneralFieldTheory.CopyA
// Imports: public import Init public meta import Init public import GeneralFieldTheory.BallReach public import GeneralFieldTheory.ConcreteLocalDefect public import GeneralFieldTheory.ConcreteThirdMoment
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
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyA___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyA___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyA(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyA___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyA___redArg(lean_object* v_p_1_){
_start:
{
lean_inc_ref(v_p_1_);
return v_p_1_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyA___redArg___boxed(lean_object* v_p_2_){
_start:
{
lean_object* v_res_3_; 
v_res_3_ = lp_GeneralFieldTheory_GeneralFieldTheory_copyA___redArg(v_p_2_);
lean_dec_ref(v_p_2_);
return v_res_3_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyA(lean_object* v_m_4_, lean_object* v_p_5_){
_start:
{
lean_inc_ref(v_p_5_);
return v_p_5_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyA___boxed(lean_object* v_m_6_, lean_object* v_p_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = lp_GeneralFieldTheory_GeneralFieldTheory_copyA(v_m_6_, v_p_7_);
lean_dec_ref(v_p_7_);
lean_dec(v_m_6_);
return v_res_8_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_BallReach(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteLocalDefect(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteThirdMoment(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_CopyA(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_BallReach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteLocalDefect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteThirdMoment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
