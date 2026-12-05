import { guarded, json } from "@/lib/desk";
import { checkDeclaration, COUNTRY_HEADER, COUNTRY_NAMESPACE } from "@/lib/countrydecl";
import { countryDeclarations } from "@/lib/countryenv";
import { githubKeys } from "@/lib/submitenv";
import { readLimited } from "@/lib/submitcore";

/**
 * A contributor declares the country they are counted under on /live/countries (lib/countrydecl.ts), signed with an SSH
 * key on their GitHub account. tools/oma.sh country <CODE|none> sends it.
 */
export async function GET() {
  return json({
    namespace: COUNTRY_NAMESPACE,
    manifest: `${COUNTRY_HEADER}\nhandle <GitHub handle>\ncountry <ISO 3166-1 alpha-2 code, e.g. FR, or none>\ntime <ISO 8601 UTC, e.g. 2026-12-04T08:00:00Z>\n`,
    sign: `ssh-keygen -Y sign -n ${COUNTRY_NAMESPACE} -f ~/.ssh/id_ed25519 manifest   (a key on https://github.com/<handle>.keys)`,
    post: "POST /api/country {\"manifest\": <the manifest's text>, \"signature\": <the text of manifest.sig>}",
    effect: "the declared country replaces the one read from your GitHub profile's location on /live/countries (within about 10 minutes); country: none withdraws it",
  });
}

async function post(req: Request) {
  const text = await readLimited(req, 8_000);
  if (text === null) return json({ error: "bad_request", hint: "the body is too large" }, 413);
  let body: unknown;
  try { body = JSON.parse(text); } catch { return json({ error: "bad_request", hint: "the body must be JSON" }, 400); }
  if (!body || typeof body !== "object" || Array.isArray(body)) return json({ error: "bad_request" }, 400);
  const d = await checkDeclaration(body as Record<string, unknown>, githubKeys, new Date());
  if ("status" in d) { const { status, ...rest } = d; return json(rest, status); }
  if (!(await countryDeclarations.put(d))) return json({ error: "not_enabled", hint: "declarations are not stored on this deployment" }, 503);
  return json({ ok: true, handle: d.handle, country: d.code, time: d.time });
}
export const POST = guarded(post);
