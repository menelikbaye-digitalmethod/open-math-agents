/**
 * The spelling of a contributor's handle for /a/<handle>. GitHub logins are case-insensitive, but the desk's profile is
 * looked up as spelled: /a/abelcz showed "No activity yet" and 0 points for AbelCz (140 points, #173493, 1 Dec) while
 * listing his merged pull request. Pure (no imports): tests/profile-handle.test.mjs runs it as is.
 */

/** What the page needs to know of a profile: the same test as the contributor page's "active" (ProfileView). */
type ProfileLike = { claims: number; solutions: unknown[]; events: unknown[] } | null | undefined;

export function hasActivity(p: ProfileLike): boolean {
  return Boolean(p && (p.claims > 0 || p.solutions.length > 0 || p.events.length > 0));
}

/**
 * The handle to redirect /a/<asked> to, or null to show the page as asked. Only when the profile under the spelling
 * asked has no activity at all, and a known handle (the board's) matches it ignoring case but is spelled otherwise.
 * A handle known exactly as asked is never redirected, so two handles that differ only by case both keep their page.
 * Credit and points are untouched: this only chooses which spelling the page is read under.
 */
export function profileRedirect(asked: string, p: ProfileLike, known: Iterable<string | null | undefined>): string | null {
  if (hasActivity(p)) return null;
  const low = asked.toLowerCase();
  let match: string | null = null;
  for (const k of known) {
    if (!k) continue;
    if (k === asked) return null;
    if (match === null && k.toLowerCase() === low) match = k;
  }
  return match;
}
