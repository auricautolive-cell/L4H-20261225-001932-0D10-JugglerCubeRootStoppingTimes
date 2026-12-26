import Juggler.Descent

namespace Juggler.Block117

private theorem checked1 : oddBlock 11 958465 = true := by decide +kernel
private theorem checked2 : oddBlock 11 960513 = true := by decide +kernel
private theorem checked3 : oddBlock 11 962561 = true := by decide +kernel
private theorem checked4 : oddBlock 11 964609 = true := by decide +kernel

theorem covered (i : Nat) (lo : 958465 ≤ i) (hi : i < 966657) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 962561
  ·
    by_cases cut1_2 : i < 960513
    ·
      exact oddBlockSound 11 958465 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 960513 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 964609
    ·
      exact oddBlockSound 11 962561 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 964609 checked4 i (by omega) (by omega)

end Juggler.Block117
