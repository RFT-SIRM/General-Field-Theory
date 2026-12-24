// Lean compiler output
// Module: GeneralFieldTheory.GlueSplit
// Imports: public import Init public meta import Init public import GeneralFieldTheory.RecurrenceReduction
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
lean_object* lean_nat_pow(lean_object*, lean_object*);
static const lean_ctor_object lp_GeneralFieldTheory_GeneralFieldTheory_cornerO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerO___closed__0 = (const lean_object*)&lp_GeneralFieldTheory_GeneralFieldTheory_cornerO___closed__0_value;
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerO(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerO___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerX(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerX___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_gAB(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_gAB___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerO(lean_object* v_m_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = ((lean_object*)(lp_GeneralFieldTheory_GeneralFieldTheory_cornerO___closed__0));
return v___x_4_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerO___boxed(lean_object* v_m_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = lp_GeneralFieldTheory_GeneralFieldTheory_cornerO(v_m_5_);
lean_dec(v_m_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerX(lean_object* v_m_7_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_8_ = lean_unsigned_to_nat(2u);
v___x_9_ = lean_nat_pow(v___x_8_, v_m_7_);
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_11_, 0, v___x_9_);
lean_ctor_set(v___x_11_, 1, v___x_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_cornerX___boxed(lean_object* v_m_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = lp_GeneralFieldTheory_GeneralFieldTheory_cornerX(v_m_12_);
lean_dec(v_m_12_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_gAB(lean_object* v_m_14_){
_start:
{
lean_object* v___x_15_; 
v___x_15_ = lp_GeneralFieldTheory_GeneralFieldTheory_cornerX(v_m_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* lp_GeneralFieldTheory_GeneralFieldTheory_gAB___boxed(lean_object* v_m_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = lp_GeneralFieldTheory_GeneralFieldTheory_gAB(v_m_16_);
lean_dec(v_m_16_);
return v_res_17_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_RecurrenceReduction(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueSplit(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_RecurrenceReduction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
