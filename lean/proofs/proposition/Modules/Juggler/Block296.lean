import Juggler.Descent

namespace Juggler.Block296

private theorem checked1 : oddBlock 11 2424833 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2426881 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2428929 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2430977 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2424833 ≤ i) (hi : i < 2433025) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2428929
  ·
    by_cases cut1_2 : i < 2426881
    ·
      exact oddBlockSound 11 2424833 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2426881 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2430977
    ·
      exact oddBlockSound 11 2428929 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2430977 checked4 i (by omega) (by omega)

end Juggler.Block296
