// Lean compiler output
// Module: GeneralFieldTheory.BlockFlattening
// Imports: public import Init public meta import Init public import GeneralFieldTheory.UnitaryMoments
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
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_flattenBlocks___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_flattenBlocks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_flattenBlocks___redArg(lean_object* v_M_1_, lean_object* v_a_2_, lean_object* v_b_3_){
_start:
{
lean_object* v_fst_4_; lean_object* v_snd_5_; lean_object* v_fst_6_; lean_object* v_snd_7_; lean_object* v___x_8_; 
v_fst_4_ = lean_ctor_get(v_a_2_, 0);
lean_inc(v_fst_4_);
v_snd_5_ = lean_ctor_get(v_a_2_, 1);
lean_inc(v_snd_5_);
lean_dec_ref(v_a_2_);
v_fst_6_ = lean_ctor_get(v_b_3_, 0);
lean_inc(v_fst_6_);
v_snd_7_ = lean_ctor_get(v_b_3_, 1);
lean_inc(v_snd_7_);
lean_dec_ref(v_b_3_);
v___x_8_ = lean_apply_4(v_M_1_, v_fst_4_, v_fst_6_, v_snd_5_, v_snd_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_flattenBlocks(lean_object* v_V_9_, lean_object* v_S_10_, lean_object* v_M_11_, lean_object* v_a_12_, lean_object* v_b_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lp_GeneralFieldTheory_GeneralFieldTheory_flattenBlocks___redArg(v_M_11_, v_a_12_, v_b_13_);
return v___x_14_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_UnitaryMoments(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_BlockFlattening(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_UnitaryMoments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
