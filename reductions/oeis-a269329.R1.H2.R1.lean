import OMAReductions.R_oeis_a269329_R1
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.R_oeis_a269329_R1_H2_R1

private def represented (n : ℕ) : Prop :=
  (Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n=p+q) ∧
  (Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n=2*p+q)

private theorem even_case (m p : ℕ) (h : Even m) (hp : p.Prime)
    (hq : (m-p).Prime) (hn : p < m-p) : represented m := by
  have he := Nat.even_iff.mp h
  refine ⟨fun _ => ⟨p,m-p,hp,hq,by omega,by omega⟩,fun ho => ?_⟩
  have hr := Nat.odd_iff.mp ho
  omega

private theorem odd_case (m p : ℕ) (h : Odd m) (hp : p.Prime)
    (hq : (m-2*p).Prime) (hle : 2*p < m) (hn : 3*p ≠ m) : represented m := by
  have ho := Nat.odd_iff.mp h
  refine ⟨fun he => ?_,fun _ => ⟨p,m-2*p,hp,hq,by omega,by omega⟩⟩
  have hr := Nat.even_iff.mp he
  omega

private theorem part0 (i : Fin 32) : represented (301+i.val) := by
  fin_cases i
  · exact odd_case 301 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 302 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 303 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 304 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 305 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 306 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 307 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 308 31 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 309 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 310 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 311 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 312 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 313 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 314 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 315 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 316 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 317 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 318 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 319 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 320 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 321 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 322 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 323 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 324 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 325 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 326 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 327 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 328 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 329 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 330 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 331 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 332 19 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part1 (i : Fin 32) : represented (333+i.val) := by
  fin_cases i
  · exact odd_case 333 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 334 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 335 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 336 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 337 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 338 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 339 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 340 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 341 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 342 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 343 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 344 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 345 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 346 29 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 347 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 348 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 349 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 350 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 351 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 352 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 353 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 354 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 355 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 356 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 357 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 358 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 359 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 360 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 361 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 362 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 363 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 364 5 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part2 (i : Fin 32) : represented (365+i.val) := by
  fin_cases i
  · exact odd_case 365 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 366 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 367 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 368 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 369 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 370 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 371 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 372 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 373 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 374 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 375 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 376 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 377 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 378 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 379 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 380 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 381 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 382 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 383 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 384 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 385 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 386 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 387 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 388 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 389 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 390 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 391 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 392 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 393 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 394 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 395 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 396 7 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part3 (i : Fin 32) : represented (397+i.val) := by
  fin_cases i
  · exact odd_case 397 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 398 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 399 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 400 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 401 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 402 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 403 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 404 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 405 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 406 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 407 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 408 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 409 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 410 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 411 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 412 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 413 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 414 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 415 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 416 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 417 17 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 418 17 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 419 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 420 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 421 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 422 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 423 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 424 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 425 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 426 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 427 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 428 7 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part4 (i : Fin 32) : represented (429+i.val) := by
  fin_cases i
  · exact odd_case 429 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 430 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 431 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 432 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 433 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 434 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 435 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 436 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 437 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 438 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 439 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 440 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 441 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 442 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 443 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 444 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 445 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 446 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 447 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 448 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 449 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 450 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 451 31 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 452 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 453 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 454 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 455 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 456 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 457 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 458 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 459 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 460 3 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part5 (i : Fin 32) : represented (461+i.val) := by
  fin_cases i
  · exact odd_case 461 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 462 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 463 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 464 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 465 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 466 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 467 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 468 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 469 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 470 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 471 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 472 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 473 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 474 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 475 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 476 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 477 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 478 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 479 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 480 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 481 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 482 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 483 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 484 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 485 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 486 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 487 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 488 31 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 489 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 490 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 491 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 492 5 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part6 (i : Fin 32) : represented (493+i.val) := by
  fin_cases i
  · exact odd_case 493 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 494 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 495 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 496 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 497 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 498 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 499 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 500 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 501 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 502 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 503 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 504 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 505 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 506 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 507 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 508 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 509 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 510 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 511 31 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 512 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 513 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 514 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 515 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 516 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 517 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 518 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 519 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 520 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 521 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 522 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 523 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 524 3 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part7 (i : Fin 32) : represented (525+i.val) := by
  fin_cases i
  · exact odd_case 525 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 526 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 527 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 528 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 529 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 530 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 531 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 532 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 533 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 534 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 535 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 536 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 537 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 538 17 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 539 41 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 540 17 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 541 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 542 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 543 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 544 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 545 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 546 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 547 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 548 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 549 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 550 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 551 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 552 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 553 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 554 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 555 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 556 47 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part8 (i : Fin 32) : represented (557+i.val) := by
  fin_cases i
  · exact odd_case 557 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 558 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 559 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 560 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 561 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 562 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 563 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 564 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 565 31 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 566 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 567 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 568 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 569 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 570 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 571 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 572 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 573 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 574 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 575 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 576 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 577 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 578 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 579 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 580 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 581 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 582 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 583 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 584 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 585 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 586 17 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 587 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 588 11 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part9 (i : Fin 32) : represented (589+i.val) := by
  fin_cases i
  · exact odd_case 589 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 590 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 591 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 592 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 593 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 594 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 595 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 596 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 597 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 598 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 599 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 600 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 601 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 602 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 603 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 604 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 605 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 606 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 607 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 608 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 609 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 610 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 611 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 612 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 613 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 614 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 615 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 616 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 617 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 618 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 619 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 620 3 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part10 (i : Fin 32) : represented (621+i.val) := by
  fin_cases i
  · exact odd_case 621 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 622 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 623 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 624 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 625 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 626 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 627 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 628 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 629 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 630 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 631 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 632 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 633 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 634 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 635 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 636 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 637 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 638 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 639 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 640 23 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 641 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 642 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 643 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 644 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 645 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 646 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 647 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 648 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 649 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 650 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 651 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 652 5 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part11 (i : Fin 32) : represented (653+i.val) := by
  fin_cases i
  · exact odd_case 653 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 654 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 655 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 656 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 657 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 658 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 659 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 660 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 661 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 662 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 663 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 664 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 665 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 666 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 667 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 668 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 669 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 670 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 671 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 672 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 673 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 674 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 675 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 676 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 677 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 678 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 679 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 680 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 681 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 682 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 683 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 684 7 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part12 (i : Fin 32) : represented (685+i.val) := by
  fin_cases i
  · exact odd_case 685 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 686 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 687 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 688 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 689 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 690 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 691 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 692 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 693 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 694 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 695 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 696 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 697 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 698 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 699 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 700 17 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 701 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 702 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 703 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 704 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 705 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 706 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 707 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 708 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 709 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 710 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 711 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 712 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 713 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 714 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 715 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 716 7 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part13 (i : Fin 32) : represented (717+i.val) := by
  fin_cases i
  · exact odd_case 717 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 718 17 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 719 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 720 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 721 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 722 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 723 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 724 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 725 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 726 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 727 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 728 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 729 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 730 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 731 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 732 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 733 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 734 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 735 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 736 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 737 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 738 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 739 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 740 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 741 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 742 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 743 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 744 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 745 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 746 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 747 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 748 5 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part14 (i : Fin 32) : represented (749+i.val) := by
  fin_cases i
  · exact odd_case 749 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 750 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 751 37 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 752 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 753 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 754 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 755 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 756 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 757 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 758 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 759 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 760 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 761 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 762 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 763 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 764 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 765 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 766 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 767 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 768 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 769 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 770 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 771 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 772 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 773 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 774 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 775 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 776 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 777 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 778 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 779 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 780 7 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem part15 (i : Fin 32) : represented (781+i.val) := by
  fin_cases i
  · exact odd_case 781 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 782 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 783 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 784 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 785 17 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 786 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 787 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 788 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 789 19 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 790 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 791 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 792 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 793 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 794 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 795 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 796 23 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 797 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 798 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 799 13 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 800 3 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 801 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 802 5 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 803 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 804 7 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 805 31 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 806 19 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 807 5 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 808 11 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 809 11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 810 13 (by decide) (by norm_num) (by norm_num) (by decide)
  · exact odd_case 811 7 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact even_case 812 3 (by decide) (by norm_num) (by norm_num) (by decide)

private theorem checked (n : ℕ) (hlo : 300 < n) (hhi : n ≤ 812) : represented n := by
  let q := (n-301)/32
  let j : Fin 32 := ⟨(n-301)%32,Nat.mod_lt _ (by decide)⟩
  have hq : q < 16 := by dsimp [q]; omega
  have he : n = 301+32*q+j.val := by dsimp [q,j]; omega
  revert he
  interval_cases q
  · intro he
    exact he.symm ▸ part0 j
  · intro he
    exact he.symm ▸ part1 j
  · intro he
    exact he.symm ▸ part2 j
  · intro he
    exact he.symm ▸ part3 j
  · intro he
    exact he.symm ▸ part4 j
  · intro he
    exact he.symm ▸ part5 j
  · intro he
    exact he.symm ▸ part6 j
  · intro he
    exact he.symm ▸ part7 j
  · intro he
    exact he.symm ▸ part8 j
  · intro he
    exact he.symm ▸ part9 j
  · intro he
    exact he.symm ▸ part10 j
  · intro he
    exact he.symm ▸ part11 j
  · intro he
    exact he.symm ▸ part12 j
  · intro he
    exact he.symm ▸ part13 j
  · intro he
    exact he.symm ▸ part14 j
  · intro he
    exact he.symm ▸ part15 j

/-- The smaller prime in a distinct Goldbach pair lies below the midpoint. -/
def H1 : Prop := ∀ m : ℕ, 812 < 2*m →
    ∃ p : ℕ, p < m ∧ p.Prime ∧ (2*m-p).Prime

/-- A Lemoine pair is distinct precisely when 3p differs from the input. -/
def H2 : Prop := ∀ n : ℕ, 812 < n → Odd n →
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a269329_R1.H2 := by
  intro h1 h2 n hn _
  by_cases small : n ≤ 812
  · exact checked n hn small
  constructor
  · rintro ⟨m,hm⟩
    have hb : 812 < 2*m := by omega
    obtain ⟨p,hp,hpp,hq⟩ := h1 m hb
    refine ⟨p,2*m-p,hpp,hq,by omega,by omega⟩
  · intro ho
    obtain ⟨p,hp,hd,hpp,hq⟩ := h2 n (by omega) ho
    exact (odd_case n p ho hpp hq hp hd).2 ho

end OMA.R_oeis_a269329_R1_H2_R1
