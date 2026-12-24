// Lean compiler output
// Module: GeneralFieldTheory
// Imports: public import Init public meta import Init public import GeneralFieldTheory.Model public import GeneralFieldTheory.Recurrence public import GeneralFieldTheory.TraceMoments public import GeneralFieldTheory.UnitaryMoments public import GeneralFieldTheory.BlockFlattening public import GeneralFieldTheory.ConcreteMoments public import GeneralFieldTheory.ThirdMoments public import GeneralFieldTheory.ConcreteThirdMoment public import GeneralFieldTheory.MatrixLocality public import GeneralFieldTheory.BlockLocality public import GeneralFieldTheory.GraphDistance public import GeneralFieldTheory.ConcreteLocalDefect public import GeneralFieldTheory.TransferLocality public import GeneralFieldTheory.BallReach public import GeneralFieldTheory.CopyA public import GeneralFieldTheory.CopyABall public import GeneralFieldTheory.CopyB public import GeneralFieldTheory.CopyC public import GeneralFieldTheory.LevelRecurrence public import GeneralFieldTheory.CornerDistance public import GeneralFieldTheory.NearCorners public import GeneralFieldTheory.CopyBExt public import GeneralFieldTheory.RecurrenceReduction public import GeneralFieldTheory.GlueSplit public import GeneralFieldTheory.ClosureLocality public import GeneralFieldTheory.GlueAB public import GeneralFieldTheory.GlueABClosure public import GeneralFieldTheory.GlueABEntries public import GeneralFieldTheory.GlueABLocal public import GeneralFieldTheory.CopyCExt public import GeneralFieldTheory.GlueAC public import GeneralFieldTheory.GlueACClosure public import GeneralFieldTheory.GlueACLocal public import GeneralFieldTheory.FlipCompat public import GeneralFieldTheory.GlueBC public import GeneralFieldTheory.GlueBCClosure public import GeneralFieldTheory.GlueBCLocal public import GeneralFieldTheory.GlueBalls public import GeneralFieldTheory.GlueSums public import GeneralFieldTheory.RemainderSet public import GeneralFieldTheory.RemainderSum public import GeneralFieldTheory.StatementT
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
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_Model(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_Recurrence(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_TraceMoments(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_UnitaryMoments(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_BlockFlattening(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteMoments(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ThirdMoments(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteThirdMoment(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_MatrixLocality(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_BlockLocality(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GraphDistance(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteLocalDefect(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_TransferLocality(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_BallReach(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_CopyA(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_CopyABall(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_CopyB(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_CopyC(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_LevelRecurrence(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_CornerDistance(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_NearCorners(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_CopyBExt(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_RecurrenceReduction(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueSplit(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_ClosureLocality(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueAB(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueABClosure(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueABEntries(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueABLocal(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_CopyCExt(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueAC(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueACClosure(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueACLocal(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_FlipCompat(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBC(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBCClosure(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBCLocal(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBalls(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_GlueSums(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_RemainderSet(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_RemainderSum(uint8_t builtin);
lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory_StatementT(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GeneralFieldTheory_GeneralFieldTheory(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_Recurrence(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_TraceMoments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_UnitaryMoments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_BlockFlattening(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteMoments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ThirdMoments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteThirdMoment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_MatrixLocality(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_BlockLocality(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GraphDistance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ConcreteLocalDefect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_TransferLocality(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_BallReach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_CopyA(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_CopyABall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_CopyB(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_CopyC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_LevelRecurrence(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_CornerDistance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_NearCorners(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_CopyBExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_RecurrenceReduction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueSplit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_ClosureLocality(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueAB(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueABClosure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueABEntries(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueABLocal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_CopyCExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueAC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueACClosure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueACLocal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_FlipCompat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBCClosure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBCLocal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueBalls(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_GlueSums(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_RemainderSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_RemainderSum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_GeneralFieldTheory_GeneralFieldTheory_StatementT(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
