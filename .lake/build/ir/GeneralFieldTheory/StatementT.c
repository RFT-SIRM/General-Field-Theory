// Lean compiler output
// Module: GeneralFieldTheory.StatementT
// Imports: public import Init public meta import Init public import GeneralFieldTheory.GasketTriangleGeometry public import EvgenyTheorem.EdgeSplit public import EvgenyTheorem.SGStruct public import EvgenyTheorem.FluxSplit public import EvgenyTheorem.GlueCornerGeom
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
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GasketTriangleGeometry(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem_EdgeSplit(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem_SGStruct(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem_FluxSplit(uint8_t builtin);
lean_object* initialize_EvgenyTheorem_EvgenyTheorem_GlueCornerGeom(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_StatementT(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GasketTriangleGeometry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem_EdgeSplit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem_SGStruct(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem_FluxSplit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_EvgenyTheorem_EvgenyTheorem_GlueCornerGeom(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
