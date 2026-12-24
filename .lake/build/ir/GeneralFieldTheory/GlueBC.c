// Lean compiler output
// Module: GeneralFieldTheory.GlueBC
// Imports: public import Init public meta import Init public import GeneralFieldTheory.FlipCompat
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
lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerY(lean_object*);
lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_copyB(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_gBC(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_gBC___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_gBC(lean_object* v_m_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lp_GeneralFieldTheory_GeneralFieldTheory_cornerY(v_m_1_);
v___x_3_ = lp_GeneralFieldTheory_GeneralFieldTheory_copyB(v_m_1_, v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_gBC___boxed(lean_object* v_m_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = lp_GeneralFieldTheory_GeneralFieldTheory_gBC(v_m_4_);
lean_dec(v_m_4_);
return v_res_5_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_FlipCompat(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBC(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_FlipCompat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
