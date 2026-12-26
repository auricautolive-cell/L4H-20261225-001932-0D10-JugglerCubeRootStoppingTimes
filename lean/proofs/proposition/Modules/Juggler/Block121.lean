import Juggler.Descent

namespace Juggler.Block121

private theorem checked1 : oddBlock 11 991233 = true := by decide +kernel
private theorem checked2 : oddBlock 11 993281 = true := by decide +kernel
private theorem checked3 : oddBlock 11 995329 = true := by decide +kernel
private theorem checked4 : oddBlock 11 997377 = true := by decide +kernel

theorem covered (i : Nat) (lo : 991233 ≤ i) (hi : i < 999425) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 995329
  ·
    by_cases cut1_2 : i < 993281
    ·
      exact oddBlockSound 11 991233 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 993281 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 997377
    ·
      exact oddBlockSound 11 995329 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 997377 checked4 i (by omega) (by omega)

end Juggler.Block121
